//! Binding structure of a definition: which symbol occurrence refers to which binder.
//! Variables, regions and type parameters share one namespace. Assumes a shape-valid tree.
use crate::schema::is_reserved;
use crate::tree::*;
use std::collections::HashMap;

type Env = HashMap<String, Path>;

#[derive(Default)]
pub struct Scope {
    /// binder path -> name, in introduction order
    pub binders: Vec<(Path, String)>,
    /// occurrence path -> (symbol, binder path if it is bound in this definition)
    pub uses: HashMap<Path, (String, Option<Path>)>,
    /// the definition declares the effect expand: the head of a form over trees (at, num...) names no definition
    expand: bool,
}

pub fn self_path() -> Path {
    vec![1]
}

impl Scope {
    fn bind(&mut self, env: &mut Env, s: &Tree, p: Path) {
        let name = s.s().unwrap_or("").to_string();
        self.binders.push((p.clone(), name.clone()));
        env.insert(name, p);
    }

    /// local: a position that can only hold a local name (region, borrowed variable)
    fn usage(&mut self, s: &Tree, p: Path, env: &Env, local: bool) {
        let name = match s.s() {
            Some(n) if !is_reserved(n) => n,
            _ => return,
        };
        let b = env.get(name.split('.').next().unwrap_or("")).cloned();
        if b.is_some() || !local {
            self.uses.insert(p, (name.to_string(), b));
        }
    }

    fn definition(&mut self, t: &Tree) {
        let f = fields(t);
        self.expand = f.get(":eff").map_or(false, |(v, _)| v.items().iter().any(|e| e.is("expand")));
        let mut env = Env::new();
        self.bind(&mut env, t.at(1), self_path());
        if let Some((v, i)) = f.get(":rgn") {
            for (j, r) in v.items().iter().enumerate() {
                self.bind(&mut env, r, vec![i, j]);
            }
        }
        if let Some((v, i)) = f.get(":gen") {
            for (j, g) in v.items().iter().enumerate() {
                self.bind(&mut env, g.at(0), vec![i, j, 0]);
            }
        }
        if t.head() == Some("deftype") {
            if let Some((body, i)) = f.get(":body") {
                if body.head() == Some("->") {
                    self.ty(body, vec![i], &env);
                    return;
                }
                for (j, item) in body.items().iter().enumerate().skip(1) {
                    for (k, ty) in item.items().iter().enumerate().skip(1) {
                        self.ty(ty, vec![i, j, k], &env);
                    }
                }
            }
            return;
        }
        let mut penv = env.clone();
        if let Some((v, i)) = f.get(":in") {
            for (j, prm) in v.items().iter().enumerate() {
                self.ty(prm.at(1), vec![i, j, 1], &env);
            }
            for (j, prm) in v.items().iter().enumerate() {
                self.bind(&mut penv, prm.at(0), vec![i, j, 0]);
            }
        }
        let mut oenv = penv.clone();
        if let Some((v, i)) = f.get(":out") {
            self.ty(v.at(1), vec![i, 1], &env);
            self.bind(&mut oenv, v.at(0), vec![i, 0]);
        }
        if let Some((v, i)) = f.get(":eff") {
            for (j, e) in v.items().iter().enumerate() {
                self.eff(e, vec![i, j], &env);
            }
        }
        if let Some((v, i)) = f.get(":pre") {
            self.expr(v, vec![i], &penv);
        }
        if let Some((v, i)) = f.get(":post") {
            self.expr(v, vec![i], &oenv);
        }
        if let Some((v, i)) = f.get(":dec") {
            for (j, e) in v.items().iter().enumerate() {
                self.expr(e, vec![i, j], &penv);
            }
        }
        if let Some((v, i)) = f.get(":body") {
            self.expr(v, vec![i], &penv);
        }
    }

    fn tbinds(&mut self, v: &Tree, p: &Path, env: &Env) -> Env {
        let mut env = env.clone();
        for (i, b) in v.items().iter().enumerate() {
            self.ty(b.at(1), pj(p, &[i, 1]), &env);
            self.bind(&mut env, b.at(0), pj(p, &[i, 0]));
        }
        env
    }

    fn expr(&mut self, t: &Tree, p: Path, env: &Env) {
        if t.is_sym() {
            return self.usage(t, p, env, false);
        }
        if !t.is_list() || t.len() == 0 {
            return;
        }
        let n = t.len();
        match t.head().unwrap_or("") {
            "hole" => {
                if n == 2 {
                    self.ty(t.at(1), pj(&p, &[1]), env);
                }
            }
            "let" => {
                let mut env = env.clone();
                for (i, b) in t.at(1).items().iter().enumerate() {
                    self.expr(b.at(1), pj(&p, &[1, i, 1]), &env);
                    self.bind(&mut env, b.at(0), pj(&p, &[1, i, 0]));
                }
                self.expr(t.at(2), pj(&p, &[2]), &env);
            }
            "loop" => {
                let mut env2 = env.clone();
                for (i, b) in t.at(1).items().iter().enumerate() {
                    self.expr(b.at(1), pj(&p, &[1, i, 1]), env);
                }
                for (i, b) in t.at(1).items().iter().enumerate() {
                    self.bind(&mut env2, b.at(0), pj(&p, &[1, i, 0]));
                }
                let mut i = 2;
                while i < n {
                    if t.at(i).is_kw(":dec") {
                        for (j, e) in t.at(i + 1).items().iter().enumerate() {
                            self.expr(e, pj(&p, &[i + 1, j]), &env2);
                        }
                        i += 2;
                    } else if matches!(t.at(i), Tree::Kw(_)) {
                        self.expr(t.at(i + 1), pj(&p, &[i + 1]), &env2);
                        i += 2;
                    } else {
                        self.expr(t.at(i), pj(&p, &[i]), &env2);
                        i += 1;
                    }
                }
            }
            "match" => {
                self.expr(t.at(1), pj(&p, &[1]), env);
                for (i, arm) in t.items().iter().enumerate().skip(2) {
                    let mut env2 = env.clone();
                    self.pat(arm.at(0), pj(&p, &[i, 0]), &mut env2);
                    self.expr(arm.at(1), pj(&p, &[i, 1]), &env2);
                }
            }
            "region" => {
                if n == 5 {
                    self.expr(t.at(3), pj(&p, &[3]), env);
                }
                let mut env = env.clone();
                self.bind(&mut env, t.at(1), pj(&p, &[1]));
                self.expr(t.at(n - 1), pj(&p, &[n - 1]), &env);
            }
            "device" => {
                self.expr(t.at(2).at(2), pj(&p, &[2, 2]), env);
                self.ty(t.at(2).at(1), pj(&p, &[2, 1]), env);
                let mut env = env.clone();
                self.bind(&mut env, t.at(1), pj(&p, &[1]));
                self.bind(&mut env, t.at(2).at(0), pj(&p, &[2, 0]));
                self.expr(t.at(3), pj(&p, &[3]), &env);
            }
            "slice-as" => {
                self.ty(t.at(1), pj(&p, &[1]), env);
                self.usage(t.at(2), pj(&p, &[2]), env, true);
                self.expr(t.at(3), pj(&p, &[3]), env);
                self.expr(t.at(4), pj(&p, &[4]), env);
                let mut env = env.clone();
                self.bind(&mut env, t.at(5), pj(&p, &[5]));
                self.expr(t.at(6), pj(&p, &[6]), &env);
            }
            "slice" => {
                self.usage(t.at(1), pj(&p, &[1]), env, true);
                self.expr(t.at(2), pj(&p, &[2]), env);
                self.expr(t.at(3), pj(&p, &[3]), env);
                let mut env = env.clone();
                self.bind(&mut env, t.at(4), pj(&p, &[4]));
                self.expr(t.at(5), pj(&p, &[5]), &env);
            }
            "borrow" | "borrow!" => {
                self.usage(t.at(1), pj(&p, &[1]), env, true);
                let mut env = env.clone();
                self.bind(&mut env, t.at(2), pj(&p, &[2]));
                self.expr(t.at(3), pj(&p, &[3]), &env);
            }
            "new" => {
                self.usage(t.at(1), pj(&p, &[1]), env, true);
                self.expr(t.at(2), pj(&p, &[2]), env);
            }
            "the" | "cast" | "cast%" => {
                self.ty(t.at(1), pj(&p, &[1]), env);
                self.expr(t.at(2), pj(&p, &[2]), env);
            }
            "." => self.expr(t.at(1), pj(&p, &[1]), env),
            "try" => {
                self.expr(t.at(1), pj(&p, &[1]), env);
                for (i, c) in t.items().iter().enumerate().skip(2) {
                    self.ty(c.at(1).at(1), pj(&p, &[i, 1, 1]), env);
                    let mut env2 = env.clone();
                    self.bind(&mut env2, c.at(1).at(0), pj(&p, &[i, 1, 0]));
                    self.expr(c.at(2), pj(&p, &[i, 2]), &env2);
                }
            }
            "intro" | "forall" | "exists" => {
                let env2 = self.tbinds(t.at(1), &pj(&p, &[1]), env);
                self.expr(t.at(2), pj(&p, &[2]), &env2);
            }
            "obtain" => {
                let env2 = self.tbinds(t.at(1), &pj(&p, &[1]), env);
                self.expr(t.at(2), pj(&p, &[2]), env);
                self.expr(t.at(3), pj(&p, &[3]), &env2);
            }
            // a template is data: only what its unq and unq* hold is read as expressions
            "quasi" => self.template(t.at(1), pj(&p, &[1]), env),
            // (quote T): data, no names in it are read
            "quote" => {}
            "rgn" => {
                self.expr(t.at(1), pj(&p, &[1]), env);
                for (i, r) in t.items().iter().enumerate().skip(2) {
                    if !r.is("_") {
                        self.usage(r, pj(&p, &[i]), env, true);
                    }
                }
            }
            h => {
                let form = self.expand && crate::check::TREE_WORDS.contains(&h) && !env.contains_key(h);
                for (i, c) in t.items().iter().enumerate().skip(form as usize) {
                    self.expr(c, pj(&p, &[i]), env);
                }
            }
        }
    }

    fn template(&mut self, t: &Tree, p: Path, env: &Env) {
        if matches!(t.head(), Some("unq") | Some("unq*")) && t.len() == 2 {
            return self.expr(t.at(1), pj(&p, &[1]), env);
        }
        for (i, c) in t.items().iter().enumerate() {
            self.template(c, pj(&p, &[i]), env);
        }
    }

    fn pat(&mut self, t: &Tree, p: Path, env: &mut Env) {
        if let Some(s) = t.s() {
            if matches!(s, "_" | "true" | "false") {
            } else if s.contains('.') {
                self.usage(t, p, env, false);
            } else {
                self.bind(env, t, p);
            }
        } else if t.is_list() && t.len() > 0 {
            if t.at(0).is_sym() {
                self.usage(t.at(0), pj(&p, &[0]), env, false);
            }
            for (i, c) in t.items().iter().enumerate().skip(1) {
                self.pat(c, pj(&p, &[i]), env);
            }
        }
    }

    fn ty(&mut self, t: &Tree, p: Path, env: &Env) {
        if t.is_sym() {
            return self.usage(t, p, env, false);
        }
        if !t.is_list() || t.len() == 0 || is_hole(t) {
            return;
        }
        match t.head().unwrap_or("") {
            "&" | "&!" => {
                self.usage(t.at(1), pj(&p, &[1]), env, true);
                self.ty(t.at(2), pj(&p, &[2]), env);
            }
            "arr" | "own" => self.ty(t.at(1), pj(&p, &[1]), env),
            "->" => {
                let ctr = t.len() == 7 || t.len() == 9;
                let k = if t.len() == 5 || ctr { 1 } else { 0 };
                let mut inner = env.clone();
                if ctr {
                    // :pre and :post of the type see its parameters, :post its result too
                    for (i, x) in t.at(1).items().iter().enumerate() {
                        self.bind(&mut inner, x, pj(&p, &[1, i]));
                    }
                    for (i, x) in t.at(2).items().iter().enumerate() {
                        self.ty(x.at(1), pj(&p, &[2, i, 1]), &inner);
                    }
                    self.ty(t.at(3).at(1), pj(&p, &[3, 1]), &inner);
                    for (i, x) in t.at(4).items().iter().enumerate() {
                        self.eff(x, pj(&p, &[4, i]), env);
                    }
                    let mut cenv = inner.clone();
                    for (i, x) in t.at(2).items().iter().enumerate() {
                        self.bind(&mut cenv, x.at(0), pj(&p, &[2, i, 0]));
                    }
                    let mut j = 5;
                    while j + 1 < t.len() {
                        let mut e2 = cenv.clone();
                        if t.at(j).is_kw(":post") {
                            self.bind(&mut e2, t.at(3).at(0), pj(&p, &[3, 0]));
                        }
                        self.expr(t.at(j + 1), pj(&p, &[j + 1]), &e2);
                        j += 2;
                    }
                    return;
                }
                if k == 1 {
                    for (i, x) in t.at(1).items().iter().enumerate() {
                        self.bind(&mut inner, x, pj(&p, &[1, i]));
                    }
                }
                for (i, x) in t.at(1 + k).items().iter().enumerate() {
                    self.ty(x, pj(&p, &[1 + k, i]), &inner);
                }
                self.ty(t.at(2 + k), pj(&p, &[2 + k]), &inner);
                for (i, x) in t.at(3 + k).items().iter().enumerate() {
                    self.eff(x, pj(&p, &[3 + k, i]), env);
                }
            }
            "refine" => {
                self.ty(t.at(1).at(1), pj(&p, &[1, 1]), env);
                let mut env = env.clone();
                self.bind(&mut env, t.at(1).at(0), pj(&p, &[1, 0]));
                self.expr(t.at(2), pj(&p, &[2]), &env);
            }
            _ => {
                if t.at(0).is_sym() {
                    self.usage(t.at(0), pj(&p, &[0]), env, false);
                }
                for (i, x) in t.items().iter().enumerate().skip(1) {
                    self.ty(x, pj(&p, &[i]), env);
                }
            }
        }
    }

    fn eff(&mut self, t: &Tree, p: Path, env: &Env) {
        if t.is_sym() {
            return self.usage(t, p, env, true);
        }
        if !t.is_list() {
            return;
        }
        if t.head() == Some("err") {
            self.ty(t.at(1), pj(&p, &[1]), env);
        } else {
            self.usage(t.at(1), pj(&p, &[1]), env, true);
        }
    }
}

pub fn analyse(t: &Tree) -> Scope {
    let mut s = Scope::default();
    s.definition(t);
    s
}

/// Replace the nodes at the given paths.
pub fn rewrite(t: &Tree, mapping: &HashMap<Path, Tree>) -> Tree {
    fn go(t: &Tree, m: &HashMap<Path, Tree>, p: &mut Path) -> Tree {
        if let Some(x) = m.get(p) {
            return x.clone();
        }
        match t {
            Tree::List(v) => {
                let mut out = Vec::with_capacity(v.len());
                for (i, c) in v.iter().enumerate() {
                    p.push(i);
                    out.push(go(c, m, p));
                    p.pop();
                }
                list(out)
            }
            _ => t.clone(),
        }
    }
    if mapping.is_empty() {
        return t.clone();
    }
    go(t, mapping, &mut vec![])
}
