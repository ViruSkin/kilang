//! Form schemas. A tree that violates a schema is never written to the store.
use crate::tree::*;

pub const DEF_FIELDS: &[(&str, &[&str])] = &[
    ("defn", &[":doc?", ":rgn?", ":gen?", ":in", ":out", ":eff", ":pre?", ":post?", ":dec?", ":body"]),
    ("defspec", &[":doc?", ":gen?", ":in", ":out", ":pre?", ":post?", ":dec?", ":body"]),
    ("deflemma", &[":doc?", ":gen?", ":in", ":pre?", ":post", ":dec?", ":body"]),
    ("extern", &[":doc?", ":rgn?", ":gen?", ":in", ":out", ":eff", ":pre?", ":post?"]),
    ("deftype", &[":doc?", ":rgn?", ":gen?", ":tag?", ":univ?", ":body"]),
];
const UNSUPPORTED_DEFS: &[&str] = &["defmacro", "slot"];

/// e expr, t type, s binder, r region, R region or _, f field name, v variable, B ((s e)...), T ((s t)...)
pub const FORMS: &[(&str, &str)] = &[
    ("let", "Be"), ("do", "e+"), ("if", "eee"), ("the", "te"), ("cast", "te"), ("cast%", "te"), ("recur", "e*"),
    ("new", "re"), ("new-arr", "ree"), ("arr-of", "te+"), ("map-file", "reee"), ("set-at", "eee"), ("box", "e"), ("unbox", "e"), ("borrow", "vse"), ("borrow!", "vse"), ("slice", "veese"), ("slice-as", "tveese"), ("dot", "ee"), ("par", "ee"), ("deref", "e"),
    ("set!", "ee"), ("grow!", "eee"), (".", "ef"), ("get", "ee"), ("len", "e"), ("raise", "e"), ("assert", "e"), ("admit", "e"),
    ("use", "e+"), ("unfold", "e"), ("intro", "Te"), ("inst", "e+"), ("witness", "e+"), ("obtain", "Tee"),
    ("forall", "Te"), ("exists", "Te"), ("rgn", "eR+"),
];
const CUSTOM: &[&str] = &["hole", "match", "loop", "region", "device", "try"];
const MACRO_ONLY: &[&str] = &["quote", "quasi", "unq", "unq*"];
pub const TEMPLATE: &str = "a template is (quasi T): in it (unq e) and (unq* e) take one expression, unq* not as the whole template, no quasi or quote; unq and unq* only in a template";

/// operator -> arity (0 = one or more)
pub const OPS: &[(&str, usize)] = &[
    ("+", 2), ("-", 2), ("*", 2), ("/", 2), ("mod", 2), ("+%", 2), ("-%", 2), ("*%", 2),
    ("<", 2), ("<=", 2), (">", 2), (">=", 2), ("=", 2), ("!=", 2), ("and", 0), ("or", 0), ("not", 1),
    ("bit-and", 2), ("bit-or", 2), ("bit-xor", 2), ("shl", 2), ("shr", 2), ("mmio-load", 1), ("mmio-store", 2),
];
pub const INTS: &[(&str, i128, i128)] = &[
    ("i8", -128, 127), ("i16", -32768, 32767), ("i32", -2147483648, 2147483647),
    ("i64", -9223372036854775808, 9223372036854775807),
    ("u8", 0, 255), ("u16", 0, 65535), ("u32", 0, 4294967295), ("u64", 0, 18446744073709551615),
];
pub const FLOATS: &[&str] = &["f32", "f64"];
const OTHER_PRIMS: &[&str] = &["bool", "unit", "int", "str", "oom", "never", "tree"];
const TYPE_HEADS: &[&str] = &["arr", "own", "&", "&!", "->", "refine"];
pub const EFF_ATOMS: &[&str] = &["heap", "fs", "net", "io", "clock", "rand", "div", "dyn", "admit", "expand", "dev"];
const EFF_HEADS: &[&str] = &["alloc", "err", "mmio"];
const MISC: &[&str] = &["true", "false", "_", "static", "val", "aff", "lin", "struct", "enum", "catch", "@", "$"];

pub fn int_range(s: &str) -> Option<(i128, i128)> {
    INTS.iter().find(|x| x.0 == s).map(|x| (x.1, x.2))
}
pub fn is_int_ty(s: &str) -> bool {
    int_range(s).is_some()
}
pub fn is_float_ty(s: &str) -> bool {
    FLOATS.contains(&s)
}
pub fn is_prim(s: &str) -> bool {
    is_int_ty(s) || is_float_ty(s) || OTHER_PRIMS.contains(&s)
}
pub fn form_spec(s: &str) -> Option<&'static str> {
    FORMS.iter().find(|x| x.0 == s).map(|x| x.1)
}
pub fn op_arity(s: &str) -> Option<usize> {
    OPS.iter().find(|x| x.0 == s).map(|x| x.1)
}
pub fn def_fields(s: &str) -> Option<&'static [&'static str]> {
    DEF_FIELDS.iter().find(|x| x.0 == s).map(|x| x.1)
}
pub fn is_reserved(s: &str) -> bool {
    form_spec(s).is_some() || CUSTOM.contains(&s) || MACRO_ONLY.contains(&s) || op_arity(s).is_some() || is_prim(s)
        || TYPE_HEADS.contains(&s) || EFF_ATOMS.contains(&s) || EFF_HEADS.contains(&s) || def_fields(s).is_some()
        || UNSUPPORTED_DEFS.contains(&s) || MISC.contains(&s)
}
pub fn valid_binder(t: &Tree) -> bool {
    match t.s() {
        Some(s) => !is_reserved(s) && !s.contains('.') && !s.starts_with('%'),
        None => false,
    }
}
fn is_univ(t: &Tree) -> bool {
    t.is("val") || t.is("aff") || t.is("lin")
}

fn schema(head: &str, spec: &str) -> Tree {
    let mut parts = vec![head.to_string()];
    for c in spec.chars() {
        parts.push(match c {
            'e' => "expr", 't' => "type", 's' => "name", 'r' | 'R' => "region", 'f' => "field", 'v' => "var",
            'B' => "((name expr)...)", 'T' => "((name type)...)", _ => "...",
        }.to_string());
    }
    st(&format!("({})", parts.join(" ")))
}

pub struct ShapeErr {
    pub path: Path,
    pub code: &'static str,
    pub msg: String,
    pub expected: Option<Tree>,
    pub found: Option<Tree>,
}

#[derive(Default)]
pub struct Shape {
    pub errs: Vec<ShapeErr>,
}

type P<'a> = &'a [usize];

impl Shape {
    fn err(&mut self, p: P, code: &'static str, msg: &str, expected: Option<Tree>, found: Option<Tree>) {
        self.errs.push(ShapeErr { path: p.to_vec(), code, msg: msg.to_string(), expected, found });
    }

    pub fn definition(&mut self, t: &Tree) {
        let head = match t.head() {
            Some(h) if t.len() >= 2 && def_fields(h).is_some() => h,
            _ => {
                if t.is_list() && t.len() > 0 && t.at(0).s().map_or(false, |h| UNSUPPORTED_DEFS.contains(&h)) {
                    let h = t.at(0).s().unwrap();
                    let msg = if h == "defmacro" { "a macro is published or defined on its own: (publish (defmacro ...))".to_string() } else { format!("{} is not implemented in the prototype", h) };
                    self.err(&[], "E-SHAPE-UNSUPPORTED", &msg, None, None);
                } else {
                    let exp = list(DEF_FIELDS.iter().map(|x| sym(x.0)).collect());
                    self.err(&[], "E-SHAPE-FORM", "expected a definition form", Some(exp), None);
                }
                return;
            }
        };
        self.binder(t.at(1), &[1]);
        let spec = def_fields(head).unwrap();
        let allowed: Vec<&str> = spec.iter().map(|k| k.trim_end_matches('?')).collect();
        let order = list(allowed.iter().map(|k| kw(k)).collect());
        let (mut i, mut last, mut seen): (usize, i64, Vec<String>) = (2, -1, vec![]);
        while i < t.len() {
            let k = t.at(i);
            let key = match k {
                Tree::Kw(s) if allowed.contains(&&**s) => s.to_string(),
                _ => {
                    let msg = if matches!(k, Tree::Kw(_)) { "unknown field" } else { "expected a field keyword" };
                    self.err(&[i], "E-SHAPE-FIELD", msg, Some(order), Some(k.clone()));
                    return;
                }
            };
            if i + 1 >= t.len() {
                self.err(&[i], "E-SHAPE-FIELD", &format!("field {} has no value", key), None, None);
                return;
            }
            let idx = allowed.iter().position(|a| *a == key).unwrap() as i64;
            if idx <= last {
                self.err(&[i], "E-SHAPE-FIELD", &format!("field {} is duplicated or out of order", key), Some(order.clone()), None);
            }
            last = idx;
            seen.push(key.clone());
            self.field(head, &key, t.at(i + 1), &[i + 1]);
            i += 2;
        }
        for k in spec.iter().filter(|k| !k.ends_with('?')) {
            if !seen.iter().any(|s| s == k) {
                self.err(&[], "E-SHAPE-FIELD", &format!("missing field {}", k), Some(order.clone()), None);
            }
        }
    }

    fn field(&mut self, head: &str, k: &str, v: &Tree, p: P) {
        match k {
            ":doc" | ":tag" => {
                if !matches!(v, Tree::Str(_)) {
                    self.err(p, "E-SHAPE-KIND", &format!("{} must be a string", k), None, None);
                }
            }
            ":univ" => {
                if !is_univ(v) {
                    let exp = list(vec![sym("val"), sym("aff"), sym("lin")]);
                    self.err(p, "E-SHAPE-KIND", "universe expected", Some(exp), None);
                }
            }
            ":rgn" => {
                if self.lst(v, p) {
                    for (i, x) in v.items().iter().enumerate() {
                        self.binder(x, &pj(p, &[i]));
                    }
                    self.dups(v, p, false);
                }
            }
            ":gen" => {
                if self.lst(v, p) {
                    for (i, x) in v.items().iter().enumerate() {
                        if !(x.is_list() && x.len() == 2 && is_univ(x.at(1))) {
                            self.err(&pj(p, &[i]), "E-SHAPE-KIND", "type parameter", Some(st("(name val|aff|lin)")), None);
                        } else {
                            self.binder(x.at(0), &pj(p, &[i, 0]));
                        }
                    }
                    self.dups(v, p, true);
                }
            }
            ":in" => self.tbinds(v, p, true),
            ":out" => {
                if !(v.is_list() && v.len() == 2) {
                    self.err(p, "E-SHAPE-KIND", "result", Some(st("(name type)")), None);
                } else {
                    self.binder(v.at(0), &pj(p, &[0]));
                    self.ty(v.at(1), &pj(p, &[1]));
                }
            }
            ":eff" => {
                if self.lst(v, p) {
                    for (i, x) in v.items().iter().enumerate() {
                        self.eff(x, &pj(p, &[i]));
                    }
                }
            }
            ":pre" | ":post" => self.expr(v, p),
            ":dec" => {
                if self.lst(v, p) {
                    for (i, x) in v.items().iter().enumerate() {
                        self.expr(x, &pj(p, &[i]));
                    }
                }
            }
            ":body" => {
                if head == "deftype" {
                    self.typebody(v, p)
                } else {
                    self.expr(v, p)
                }
            }
            _ => {}
        }
    }

    fn typebody(&mut self, v: &Tree, p: P) {
        let exp = st("(struct (field type)...) | (enum (ctor type...)...) | (-> ...)");
        // a function type: the definition gives it a name, and the name is that type
        if v.head() == Some("->") {
            self.ty(v, p);
            return;
        }
        if !v.head_in(&["struct", "enum"]) {
            self.err(p, "E-SHAPE-KIND", "type body", Some(exp), None);
            return;
        }
        let is_struct = v.head() == Some("struct");
        let mut seen: Vec<String> = vec![];
        for (i, item) in v.items().iter().enumerate().skip(1) {
            let name = item.head().filter(|n| !n.contains('.'));
            let ok = name.is_some() && (!is_struct || item.len() == 2);
            if !ok {
                self.err(&pj(p, &[i]), "E-SHAPE-KIND", "type body item", Some(exp.clone()), None);
                continue;
            }
            let name = name.unwrap();
            if seen.iter().any(|s| s == name) {
                self.err(&pj(p, &[i, 0]), "E-SHAPE-KIND", &format!("duplicate name {}", name), None, None);
            }
            seen.push(name.to_string());
            for (j, ty) in item.items().iter().enumerate().skip(1) {
                self.ty(ty, &pj(p, &[i, j]));
            }
        }
        if !is_struct && v.len() < 2 {
            self.err(p, "E-SHAPE-ARITY", "enum needs at least one constructor", Some(exp), None);
        }
    }

    /// a name given twice in :rgn, :gen or :in (each item the name, or a list that starts with it)
    fn dups(&mut self, v: &Tree, p: P, pairs: bool) {
        let mut seen: Vec<String> = vec![];
        for (i, x) in v.items().iter().enumerate() {
            let n = if pairs { if x.is_list() && x.len() >= 1 { x.at(0) } else { continue } } else { x };
            let Tree::Sym(name) = n else { continue };
            if seen.iter().any(|s| **s == **name) {
                let at = if pairs { pj(p, &[i, 0]) } else { pj(p, &[i]) };
                self.err(&at, "E-SHAPE-KIND", &format!("duplicate name {}", name), None, None);
            }
            seen.push(name.to_string());
        }
    }

    fn lst(&mut self, v: &Tree, p: P) -> bool {
        if !v.is_list() {
            self.err(p, "E-SHAPE-KIND", "expected a list", None, None);
            return false;
        }
        true
    }

    fn binder(&mut self, s: &Tree, p: P) {
        if !valid_binder(s) {
            self.err(p, "E-SHAPE-NAME", "expected a fresh name (not reserved, no dot)", None, Some(s.clone()));
        }
    }

    fn tbinds(&mut self, v: &Tree, p: P, allow_empty: bool) {
        if !self.lst(v, p) {
            return;
        }
        if v.len() == 0 && !allow_empty {
            self.err(p, "E-SHAPE-ARITY", "at least one binder expected", Some(st("((name type)...)")), None);
        }
        for (i, x) in v.items().iter().enumerate() {
            if !(x.is_list() && x.len() == 2) {
                self.err(&pj(p, &[i]), "E-SHAPE-KIND", "binder", Some(st("(name type)")), None);
            } else {
                self.binder(x.at(0), &pj(p, &[i, 0]));
                self.ty(x.at(1), &pj(p, &[i, 1]));
            }
        }
        // :in, and the binders of forall, exists, intro and obtain: no name twice
        self.dups(v, p, true);
    }

    fn binds(&mut self, v: &Tree, p: P) {
        if !self.lst(v, p) {
            return;
        }
        for (i, x) in v.items().iter().enumerate() {
            if !(x.is_list() && x.len() == 2) {
                self.err(&pj(p, &[i]), "E-SHAPE-KIND", "binding", Some(st("(name expr)")), None);
            } else {
                self.binder(x.at(0), &pj(p, &[i, 0]));
                self.expr(x.at(1), &pj(p, &[i, 1]));
            }
        }
    }

    fn symbol(&mut self, s: &Tree, p: P, what: &str) {
        if !s.is_sym() {
            self.err(p, "E-SHAPE-KIND", &format!("expected a {} name", what), None, Some(s.clone()));
        }
    }

    /// The template of a quasi: its (unq e) and (unq* e) hold expressions; top: the template itself.
    fn template(&mut self, t: &Tree, p: P, top: bool) {
        match t.head() {
            Some(h) if MACRO_ONLY.contains(&h) => {
                if (h == "unq" || h == "unq*") && t.len() == 2 && !(top && h == "unq*") {
                    self.expr(t.at(1), &pj(p, &[1]));
                } else {
                    self.err(p, "E-SHAPE-UNSUPPORTED", TEMPLATE, None, None);
                }
            }
            _ => {
                for (i, c) in t.items().iter().enumerate() {
                    self.template(c, &pj(p, &[i]), false);
                }
            }
        }
    }

    fn kind(&mut self, k: char, a: &Tree, p: P) {
        match k {
            'e' => self.expr(a, p),
            't' => self.ty(a, p),
            's' => self.binder(a, p),
            'r' | 'R' => self.symbol(a, p, "region"),
            'f' => self.symbol(a, p, "field"),
            'v' => self.symbol(a, p, "variable"),
            'B' => self.binds(a, p),
            'T' => self.tbinds(a, p, false),
            _ => {}
        }
    }

    fn expr(&mut self, t: &Tree, p: P) {
        if matches!(t, Tree::Kw(_)) {
            self.err(p, "E-SHAPE-KIND", "keyword where an expression is expected", None, Some(t.clone()));
            return;
        }
        if !t.is_list() || t.len() == 0 {
            return;
        }
        let h = t.head().unwrap_or("");
        let n = t.len();
        if let Some(spec) = form_spec(h) {
            let mut kinds: Vec<char> = spec.chars().collect();
            let rep = if matches!(kinds.last(), Some('+') | Some('*')) { kinds.pop() } else { None };
            let args = t.tail(1);
            let minimum = kinds.len() - if rep == Some('*') { 1 } else { 0 };
            if args.len() < minimum || (rep.is_none() && args.len() != kinds.len()) {
                self.err(p, "E-SHAPE-ARITY", &format!("wrong number of children for {}", h), Some(schema(h, spec)), Some(int(args.len())));
                return;
            }
            for (i, a) in args.iter().enumerate() {
                let k = if i < kinds.len() { kinds[i] } else { *kinds.last().unwrap() };
                self.kind(k, a, &pj(p, &[i + 1]));
            }
        } else if h == "quasi" && n == 2 {
            self.template(t.at(1), &pj(p, &[1]), true);
        } else if h == "quote" && n == 2 {
            // (quote T): the tree T as written, data
        } else if MACRO_ONLY.contains(&h) {
            self.err(p, "E-SHAPE-UNSUPPORTED", TEMPLATE, None, None);
        } else if h == "hole" {
            if n > 2 {
                self.err(p, "E-SHAPE-ARITY", "hole", Some(st("(hole) | (hole type)")), Some(int(n - 1)));
            } else if n == 2 {
                self.ty(t.at(1), &pj(p, &[1]));
            }
        } else if h == "match" {
            if n < 3 {
                self.err(p, "E-SHAPE-ARITY", "match", Some(st("(match expr (pattern expr)...)")), Some(int(n - 1)));
                return;
            }
            self.expr(t.at(1), &pj(p, &[1]));
            for (i, arm) in t.items().iter().enumerate().skip(2) {
                if !(arm.is_list() && arm.len() == 2) {
                    self.err(&pj(p, &[i]), "E-SHAPE-KIND", "match arm", Some(st("(pattern expr)")), None);
                } else {
                    self.pattern(arm.at(0), &pj(p, &[i, 0]));
                    self.expr(arm.at(1), &pj(p, &[i, 1]));
                }
            }
        } else if h == "loop" {
            let exp = st("(loop ((name expr)...) [:inv expr] [:dec (expr...)] expr)");
            let mut rest: &[Tree] = t.tail(2);
            let ok = n >= 3;
            let mut i = 2;
            if ok {
                self.binds(t.at(1), &pj(p, &[1]));
            }
            for key in [":inv", ":dec"] {
                if ok && rest.len() >= 2 && rest[0].is_kw(key) {
                    if key == ":inv" {
                        self.expr(&rest[1], &pj(p, &[i + 1]));
                    } else if self.lst(&rest[1], &pj(p, &[i + 1])) {
                        for (j, x) in rest[1].items().iter().enumerate() {
                            self.expr(x, &pj(p, &[i + 1, j]));
                        }
                    }
                    rest = &rest[2..];
                    i += 2;
                }
            }
            if !ok || rest.len() != 1 {
                self.err(p, "E-SHAPE-ARITY", "loop", Some(exp), None);
            } else {
                self.expr(&rest[0], &pj(p, &[i]));
            }
        } else if h == "region" {
            if n == 3 {
                self.binder(t.at(1), &pj(p, &[1]));
                self.expr(t.at(2), &pj(p, &[2]));
            } else if n == 5 && t.at(2).is_kw(":buf") {
                self.binder(t.at(1), &pj(p, &[1]));
                self.expr(t.at(3), &pj(p, &[3]));
                self.expr(t.at(4), &pj(p, &[4]));
            } else {
                self.err(p, "E-SHAPE-ARITY", "region", Some(st("(region name expr) | (region name :buf expr expr)")), None);
            }
        } else if h == "device" {
            // (device d (u T address) body)
            if n == 4 && t.at(2).is_list() && t.at(2).len() == 3 {
                self.binder(t.at(1), &pj(p, &[1]));
                self.binder(t.at(2).at(0), &pj(p, &[2, 0]));
                self.ty(t.at(2).at(1), &pj(p, &[2, 1]));
                self.expr(t.at(2).at(2), &pj(p, &[2, 2]));
                self.expr(t.at(3), &pj(p, &[3]));
            } else {
                self.err(p, "E-SHAPE-ARITY", "device", Some(st("(device region (name type address) expr)")), None);
            }
        } else if h == "try" {
            let exp = st("(try expr (catch (name type) expr)...)");
            if n < 3 {
                self.err(p, "E-SHAPE-ARITY", "try needs at least one catch", Some(exp), None);
                return;
            }
            self.expr(t.at(1), &pj(p, &[1]));
            for (i, c) in t.items().iter().enumerate().skip(2) {
                if !(c.is_list() && c.len() == 3 && c.at(0).is("catch") && c.at(1).is_list() && c.at(1).len() == 2) {
                    self.err(&pj(p, &[i]), "E-SHAPE-KIND", "catch clause", Some(exp.clone()), None);
                } else {
                    self.binder(c.at(1).at(0), &pj(p, &[i, 1, 0]));
                    self.ty(c.at(1).at(1), &pj(p, &[i, 1, 1]));
                    self.expr(c.at(2), &pj(p, &[i, 2]));
                }
            }
        } else {
            // (is-word t :k): the word compared with may be a keyword
            let word = if h == "is-word" && n == 3 && matches!(t.at(2), Tree::Kw(_)) { 2 } else { n };
            for (i, c) in t.items().iter().enumerate() {
                if i != word {
                    self.expr(c, &pj(p, &[i]));
                }
            }
        }
    }

    fn pattern(&mut self, t: &Tree, p: P) {
        match t {
            Tree::Int(_) | Tree::Ref(_) => {}
            Tree::Sym(s) => {
                if !(matches!(&**s, "_" | "true" | "false") || s.contains('.')) {
                    self.binder(t, p);
                }
            }
            Tree::List(v) if !v.is_empty() && matches!(v[0], Tree::Sym(_) | Tree::Ref(_)) => {
                for (i, c) in v.iter().enumerate().skip(1) {
                    self.pattern(c, &pj(p, &[i]));
                }
            }
            _ => self.err(p, "E-SHAPE-KIND", "pattern", Some(st("_ | name | literal | type.ctor | (ctor pattern...)")), None),
        }
    }

    fn ty(&mut self, t: &Tree, p: P) {
        if matches!(t, Tree::Sym(_) | Tree::Ref(_)) || is_hole(t) {
            return;
        }
        let exp = st("name | (arr t) | (own t) | (& r t) | (&! r t) | (-> (t...) t (eff...)) | (-> (r...) (t...) t (eff...)) | (refine (v t) p) | (name t...)");
        if !t.is_list() || t.len() == 0 {
            self.err(p, "E-SHAPE-KIND", "type", Some(exp), Some(t.clone()));
            return;
        }
        let h = t.head().unwrap_or("");
        let n = t.len();
        if h == "arr" || h == "own" {
            if n != 2 {
                return self.err(p, "E-SHAPE-ARITY", "type", Some(exp), None);
            }
            self.ty(t.at(1), &pj(p, &[1]));
        } else if h == "&" || h == "&!" {
            if n != 3 {
                return self.err(p, "E-SHAPE-ARITY", "type", Some(exp), None);
            }
            self.symbol(t.at(1), &pj(p, &[1]), "region");
            self.ty(t.at(2), &pj(p, &[2]));
        } else if h == "->" {
            // (-> (t...) t (eff...)), or with region parameters of its own first: (-> (r...) (t...) t (eff...))
            // or with :pre, :post, the parameters and the result named: (-> (r...) ((x t)...) (res t) (eff...) :pre p :post q)
            let ctr = n == 7 || n == 9;
            let k = if n == 5 || ctr { 1 } else { 0 };
            if (n != 4 && n != 5 && !ctr) || !t.at(1).is_list() || !t.at(1 + k).is_list() || !t.at(3 + k).is_list() {
                return self.err(p, "E-SHAPE-ARITY", "type", Some(exp), None);
            }
            if ctr {
                let named = |x: &Tree| x.is_list() && x.len() == 2 && x.at(0).is_sym();
                let keys_ok = (t.at(5).is_kw(":pre") || t.at(5).is_kw(":post")) && (n == 7 || (t.at(5).is_kw(":pre") && t.at(7).is_kw(":post")));
                if !t.at(2).items().iter().all(named) || !named(t.at(3)) || !keys_ok {
                    return self.err(p, "E-SHAPE-ARITY", "type", Some(exp), None);
                }
                for (i, x) in t.at(1).items().iter().enumerate() {
                    self.symbol(x, &pj(p, &[1, i]), "region");
                }
                for (i, x) in t.at(2).items().iter().enumerate() {
                    self.binder(x.at(0), &pj(p, &[2, i, 0]));
                    self.ty(x.at(1), &pj(p, &[2, i, 1]));
                }
                self.binder(t.at(3).at(0), &pj(p, &[3, 0]));
                self.ty(t.at(3).at(1), &pj(p, &[3, 1]));
                for (i, x) in t.at(4).items().iter().enumerate() {
                    self.eff(x, &pj(p, &[4, i]));
                }
                let mut j = 6;
                while j < n {
                    self.expr(t.at(j), &pj(p, &[j]));
                    j += 2;
                }
                return;
            }
            if k == 1 {
                for (i, x) in t.at(1).items().iter().enumerate() {
                    self.symbol(x, &pj(p, &[1, i]), "region");
                }
            }
            for (i, x) in t.at(1 + k).items().iter().enumerate() {
                self.ty(x, &pj(p, &[1 + k, i]));
            }
            self.ty(t.at(2 + k), &pj(p, &[2 + k]));
            for (i, x) in t.at(3 + k).items().iter().enumerate() {
                self.eff(x, &pj(p, &[3 + k, i]));
            }
        } else if h == "refine" {
            if n != 3 || !(t.at(1).is_list() && t.at(1).len() == 2) {
                return self.err(p, "E-SHAPE-ARITY", "type", Some(exp), None);
            }
            self.binder(t.at(1).at(0), &pj(p, &[1, 0]));
            self.ty(t.at(1).at(1), &pj(p, &[1, 1]));
            self.expr(t.at(2), &pj(p, &[2]));
        } else if matches!(t.at(0), Tree::Sym(_) | Tree::Ref(_)) && n >= 2 {
            for (i, x) in t.items().iter().enumerate().skip(1) {
                self.ty(x, &pj(p, &[i]));
            }
        } else {
            self.err(p, "E-SHAPE-KIND", "type", Some(exp), Some(t.clone()));
        }
    }

    fn eff(&mut self, t: &Tree, p: P) {
        if t.is_sym() {
            return;
        }
        if t.is_list() && t.len() == 2 && t.head().map_or(false, |h| EFF_HEADS.contains(&h)) {
            if t.head() == Some("err") {
                self.ty(t.at(1), &pj(p, &[1]));
            } else {
                self.symbol(t.at(1), &pj(p, &[1]), "region");
            }
            return;
        }
        self.err(p, "E-SHAPE-KIND", "effect", Some(st("label | (alloc r) | (err type) | (mmio r)")), Some(t.clone()));
    }
}

pub fn shape_errors(t: &Tree) -> Vec<ShapeErr> {
    let mut s = Shape::default();
    s.definition(t);
    s.errs
}
