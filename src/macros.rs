//! Macros: (defmacro name :doc? :in ((x (syn kind))...) :out (syn kind) :body e).
//! The body is computed when a call is expanded: a small language over trees (names, numbers, true and false,
//! if, let, len, at, drop, is-word, is-name, is-list, num, + - * / mod < <= > >= = != and or not, fail, quasi,
//! and calls of macros as functions and of functions, defn defined before, whose bodies are computed too; the body
//! is checked by the types as the body of the function the macro is, see as_fn) whose value, a tree, takes the place of the call. In (quasi template), (unq e) puts in the value of e and (unq* e) the elements of a list; (quote t) is t as written, no unq in it and its names left as they are. The
//! names a template binds are made its own in each expansion (x becomes x%n). Expansion goes in passes, the
//! calls left in the result of one pass expanded by the next, at most 64. A function that declares the effect expand
//! works on trees too (type tree): in it the forms over trees are forms (check.rs checks them); its templates are
//! data, not expanded where they are written.
use crate::ops::{operr, OpError};
use crate::schema::{is_reserved, valid_binder};
use crate::tree::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

/// 0 expr, 1 ident, 2 type or pat, 3 to 5 a list of one of these
pub struct Macro {
    pub params: Vec<(String, u8)>,
    /// for each parameter (syn expr T), T
    pub tys: Vec<Option<Tree>>,
    /// :out (syn expr T): T
    pub out_ty: Option<Tree>,
    pub body: Tree,
}

const SHAPE: &str = "expected (defmacro name :doc? :in ((x (syn kind))...) :out (syn kind) :body e), kind: expr, ident, type, or list and one of these (the last parameter only)";
const SHAPE_ERR: &str = "the macro takes apart an argument that has not that shape";
const KIND_ERR: &str = "a value in the macro is not of the kind its use asks for";
const DEEP_ERR: &str = "the macro computes too long: calls nested deeper than 200, or more than 1000000 calls and turns of loops";
const FN_ERR: &str = "a function the macro calls is not one an expansion computes: what it computes is made of names, integers, true, false, (), trees, values of structs and enums and references to them; it has no arrays, regions, boxes, numbers with a point, or calls through a value";
const RANGE_ERR: &str = "a number in the macro is out of range: 2 to the 40 or more, below 0, divided by 0, or not of the type a cast asks for";
/// the numbers a macro computes with are below this
const NUM_MAX: u64 = 1 << 40;
pub const MAX_PASSES: usize = 64;
/// calls of macros and functions: how deep they may nest, and how many calls and turns of loops one expansion may make
const MAX_DEPTH: usize = 200;
const MAX_CALLS: usize = 1000000;
/// the forms of the language of macro bodies; a macro of such a name is not called from a body
const OPS: &[&str] = &["quasi", "quote", "unq", "unq*", "if", "let", "the", "loop", "recur", "fail", "len", "at", "drop", "is-word", "is-name", "is-list", "num", "not", "+", "-", "*", "/", "mod", "<", "<=", ">", ">=", "=", "!=", "and", "or", "+%", "-%", "*%", "bit-and", "bit-or", "bit-xor", "shl", "shr"];
/// what a function computed at expansion may not use: in it these are not forms
const MACRO_FORMS: &[&str] = &["unq", "unq*"];
/// the forms over trees whose names a function may give to a function of its own (see check::TREE_WORDS)
const TREE_WORDS: &[&str] = &["at", "drop", "num", "fail", "is-word", "is-name", "is-list"];
/// the binary forms on numbers and truth values
const BIN_OPS: &[&str] = &["+", "-", "*", "/", "mod", "<", "<=", ">", ">=", "=", "!=", "+%", "-%", "*%", "bit-and", "bit-or", "bit-xor", "shl", "shr"];
/// the steps of proofs: at run time, and so at expansion, they do nothing
const PROOF_STEPS: &[&str] = &["assert", "admit", "unfold", "use", "intro", "inst", "witness"];

/// A field of a definition: what follows the first child that is the keyword kw.
fn field<'t>(f: &'t Tree, kw: &str) -> Option<&'t Tree> {
    let v = f.as_list()?;
    (2..v.len()).find(|&i| v[i].is_kw(kw)).and_then(|i| v.get(i + 1))
}

/// The names of the parameters of a function (defn), if its :in reads as a list of (x T...).
fn fn_params(f: &Tree) -> Option<Vec<String>> {
    field(f, ":in")?.as_list()?.iter().map(|p| p.as_list().and_then(|p| p.first()).and_then(|x| x.s()).map(|x| x.to_string())).collect()
}

fn kind_word(t: &Tree) -> Option<u8> {
    match t.s()? {
        "expr" => Some(0),
        "ident" => Some(1),
        "type" | "pat" => Some(2),
        _ => None,
    }
}

/// The kind a schema (syn ...) says.
/// T of the schema (syn expr T).
fn syn_type(t: &Tree) -> Option<Tree> {
    if t.head() == Some("syn") && t.len() == 3 && t.at(1).is("expr") { Some(t.at(2).clone()) } else { None }
}

fn syn_kind(t: &Tree) -> Option<u8> {
    if t.head() != Some("syn") {
        return None;
    }
    match (t.len(), t.at(1).s()) {
        (3, Some("list")) => kind_word(t.at(2)).map(|k| k + 3),
        (3, Some("expr")) => Some(0),
        (2, _) => kind_word(t.at(1)),
        _ => None,
    }
}

fn args_err(want: usize, found: usize) -> OpError {
    OpError {
        code: "E-MACRO-ARGS".to_string(),
        msg: "wrong number of arguments to the macro".to_string(),
        extra: vec![("expected", int(want)), ("found", int(found))],
    }
}

/// Is n arguments the number params asks for (a list parameter, the last, takes the rest)? If not, the error.
fn check_count(params: &[(String, u8)], n: usize) -> Result<(), OpError> {
    let np = params.len();
    let list_last = params.last().map_or(false, |p| p.1 >= 3);
    let ok = if list_last { n + 1 >= np } else { n == np };
    if ok {
        Ok(())
    } else {
        Err(args_err(if list_last { np - 1 } else { np }, n))
    }
}

/// Read a macro, the shape of its definition; known says whether a name is taken. Its body is checked as the body
/// of the function it is (as_fn), by the types.
pub fn define(form: &Tree, known: &dyn Fn(&str) -> bool) -> Result<(String, Macro), OpError> {
    let name = form.at(1);
    if !valid_binder(name) {
        return operr("E-SHAPE-NAME", "expected a fresh name (not reserved, no dot)");
    }
    let name = name.s().unwrap().to_string();
    if known(&name) {
        return operr("E-MACRO-NAME", "the name is already defined");
    }
    // the fields, in this order: :doc (may be left out), :in, :out, :body
    let mut st = 0;
    let (mut inp, mut out, mut body) = (None, None, None);
    let mut i = 2;
    while i < form.len() {
        let k = form.at(i);
        if i + 1 >= form.len() || matches!(form.at(i + 1), Tree::Kw(_)) {
            return operr("E-MACRO-SHAPE", SHAPE);
        }
        let v = form.at(i + 1);
        if k.is_kw(":doc") && st == 0 && matches!(v, Tree::Str(_)) {
            st = 1;
        } else if k.is_kw(":in") && st <= 1 {
            st = 2;
            inp = Some(v);
        } else if k.is_kw(":out") && st == 2 {
            st = 3;
            out = Some(v);
        } else if k.is_kw(":body") && st == 3 {
            st = 4;
            body = Some(v);
        } else {
            return operr("E-MACRO-SHAPE", SHAPE);
        }
        i += 2;
    }
    let (inp, out, body) = match (inp, out, body) {
        (Some(a), Some(b), Some(c)) => (a, b, c),
        _ => return operr("E-MACRO-SHAPE", SHAPE),
    };
    let mut params: Vec<(String, u8)> = vec![];
    let mut tys: Vec<Option<Tree>> = vec![];
    let ps = match inp.as_list() {
        Some(v) => v,
        None => return operr("E-MACRO-SHAPE", SHAPE),
    };
    for p in ps {
        let k = syn_kind(p.at(1));
        let after_list = params.last().map_or(false, |x| x.1 >= 3);
        if !p.is_list() || p.len() != 2 || !valid_binder(p.at(0)) || k.is_none() || params.len() >= 12 || after_list {
            return operr("E-MACRO-SHAPE", SHAPE);
        }
        params.push((p.at(0).s().unwrap().to_string(), k.unwrap()));
        tys.push(syn_type(p.at(1)));
    }
    if syn_kind(out).is_none() {
        return operr("E-MACRO-SHAPE", SHAPE);
    }
    Ok((name, Macro { params, tys, out_ty: syn_type(out), body: body.clone() }))
}

/// The macro as a function over trees: (defn name :in ((x tree)...) :out (out% tree) :eff (div expand) :body e).
/// Its body is checked as such, and a body that calls the macro calls this function: a list parameter takes one
/// tree, the list.
pub fn as_fn(name: &str, m: &Macro) -> Tree {
    let tree = sym("tree");
    let params = list(m.params.iter().map(|p| list(vec![sym(&p.0), tree.clone()])).collect());
    list(vec![sym("defn"), sym(name), kw(":in"), params, kw(":out"), list(vec![sym("out%"), tree.clone()]),
              kw(":eff"), list(vec![sym("div"), sym("expand")]), kw(":body"), m.body.clone()])
}

fn is_name(t: &Tree) -> bool {
    t.is_sym() && valid_binder(t)
}

/// A value of the body of a macro: a tree, a list of trees, a number, a truth value, unit, or a value of a struct
/// or an enum: the name of its constructor as written (point, option.some) and its fields.
#[derive(Clone)]
enum Val {
    /// a tree; an argument of the call being expanded, as it is, also says which (see out_tree)
    T(Tree, Option<usize>),
    L(Vec<Tree>),
    N(u64),
    B(bool),
    U,
    R(String, Vec<Val>),
    /// a reference (borrow, borrow!): the cell the borrowed value is copied into, and the path of fields to the
    /// place in it; a borrow! writes the cell back into its variable when it ends
    P(Rc<RefCell<Val>>, Vec<usize>),
}

/// Why a computation stops: an error, a recur on its way to its loop, or a raise on its way to its try.
enum Stop {
    E(OpError),
    Recur(Vec<Val>),
    Raise(Val),
}

impl From<OpError> for Stop {
    fn from(e: OpError) -> Stop {
        Stop::E(e)
    }
}

type Res<T> = Result<T, Stop>;

fn eval_err<T>(msg: &str) -> Res<T> {
    Err(Stop::E(OpError { code: "E-MACRO-EVAL".to_string(), msg: msg.to_string(), extra: vec![] }))
}
fn shape_err<T>() -> Res<T> {
    eval_err(SHAPE_ERR)
}
fn kind_err<T>() -> Res<T> {
    eval_err(KIND_ERR)
}
fn fn_err<T>() -> Res<T> {
    eval_err(FN_ERR)
}
fn range_err<T>() -> Res<T> {
    eval_err(RANGE_ERR)
}

/// The elements of a list, or of a tree that is a list.
fn elems(v: &Val) -> Res<Vec<Tree>> {
    match v {
        Val::L(v) => Ok(v.clone()),
        Val::T(Tree::List(v), _) => Ok(v.to_vec()),
        _ => shape_err(),
    }
}

fn as_tree(v: Val) -> Tree {
    match v {
        Val::T(t, _) => t,
        Val::L(v) => list(v),
        Val::N(n) => int(n as usize),
        Val::B(b) => sym(if b { "true" } else { "false" }),
        // not put in a template: the types let only trees, numbers and truth values in
        Val::U | Val::R(..) | Val::P(..) => list(vec![]),
    }
}

/// The items of the type the deftype t defines, as written: kind "struct" or "enum", and each field (name, type)
/// or constructor (name, the types of its fields).
fn type_items(t: &Tree) -> Option<(&str, Vec<(String, usize)>)> {
    if t.head() != Some("deftype") {
        return None;
    }
    let b = field(t, ":body")?;
    let kind = b.head()?;
    if kind != "struct" && kind != "enum" {
        return None;
    }
    let mut items = vec![];
    for x in &b.as_list()?[1..] {
        match x {
            Tree::Sym(s) => items.push((s.to_string(), 0)),
            Tree::List(v) if !v.is_empty() && v[0].is_sym() => {
                items.push((v[0].s().unwrap().to_string(), if kind == "struct" { 1 } else { v.len() - 1 }))
            }
            _ => return None,
        }
    }
    Some((if kind == "struct" { "struct" } else { "enum" }, items))
}

/// How many fields the constructor of the name h takes: a struct (point) or a constructor of an enum
/// (option.some), as the program defines them (fns has the deftypes too); None if h names none.
fn ctor_arity(h: &str, fns: &HashMap<String, Tree>) -> Option<usize> {
    if let Some((t, c)) = h.split_once('.') {
        let (kind, items) = type_items(fns.get(t)?)?;
        if kind != "enum" {
            return None;
        }
        items.iter().find(|x| x.0 == c).map(|x| x.1)
    } else {
        let (kind, items) = type_items(fns.get(h)?)?;
        if kind != "struct" {
            return None;
        }
        Some(items.len())
    }
}

/// The value at the place of the reference r, and the place itself: what deref reads and set! writes.
fn place_get(c: &Rc<RefCell<Val>>, path: &[usize]) -> Res<Val> {
    let b = c.borrow();
    let mut v = &*b;
    for &i in path {
        v = match v {
            Val::R(_, fs) if i < fs.len() => &fs[i],
            _ => return kind_err(),
        };
    }
    Ok(v.clone())
}
fn place_set(c: &Rc<RefCell<Val>>, path: &[usize], x: Val) -> Res<()> {
    let mut b = c.borrow_mut();
    let mut v = &mut *b;
    for &i in path {
        v = match v {
            Val::R(_, fs) if i < fs.len() => &mut fs[i],
            _ => return kind_err(),
        };
    }
    *v = x;
    Ok(())
}

/// The bits of an integer type, and whether it is signed: u8 ... u64, i8 ... i64.
fn int_type(t: &Tree) -> Option<(u32, bool)> {
    let s = t.s()?;
    let signed = s.starts_with('i');
    if !signed && !s.starts_with('u') {
        return None;
    }
    match &s[1..] {
        "8" => Some((8, signed)),
        "16" => Some((16, signed)),
        "32" => Some((32, signed)),
        "64" => Some((64, signed)),
        _ => None,
    }
}

/// Is a raised value v of the type E a catch takes? A value of a struct or an enum by the name of its type; a
/// number, a truth value, a tree or unit by the kind of E.
fn catches(e: &Tree, v: &Val) -> bool {
    let name = match e {
        Tree::List(_) => e.head().unwrap_or(""),
        _ => e.s().unwrap_or(""),
    };
    match v {
        Val::R(c, _) => c.split('.').next() == Some(name),
        Val::N(_) => int_type(e).is_some(),
        Val::B(_) => name == "bool",
        Val::T(..) | Val::L(_) => name == "tree",
        Val::U => name == "unit",
        Val::P(..) => false,
    }
}

/// Does the value v match the pattern p? The names it binds are pushed onto env.
fn matches(p: &Tree, v: &Val, env: &mut Env, fns: &HashMap<String, Tree>) -> Res<bool> {
    Ok(match (p, v) {
        (Tree::Sym(s), _) if &**s == "_" => true,
        (Tree::Sym(s), Val::B(b)) if &**s == "true" || &**s == "false" => (&**s == "true") == *b,
        (Tree::Sym(s), Val::R(c, fs)) if s.contains('.') => &**s == c && fs.is_empty(),
        (Tree::Sym(s), _) if !s.contains('.') && &**s != "true" && &**s != "false" => {
            env.push((s.to_string(), v.clone()));
            true
        }
        (Tree::Int(n), Val::N(m)) => *n >= 0 && *n as u64 == *m,
        (Tree::List(ps), Val::R(c, fs)) if !ps.is_empty() && ps[0].is_sym() => {
            if ps[0].s() != Some(c.as_str()) || ps.len() - 1 != fs.len() {
                return Ok(false);
            }
            for (q, f) in ps[1..].iter().zip(fs) {
                if !matches(q, f, env, fns)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => return kind_err(),
    })
}

/// What an expansion computes with: the functions (defn as written, and the macros as functions), which names are global (not
/// made the template's own), the number of the expansion, and the calls of macros and functions: how deep now,
/// and how many so far (with the turns of loops).
struct Ctx<'a> {
    fns: &'a HashMap<String, Tree>,
    global: &'a dyn Fn(&str) -> bool,
    id: usize,
    depth: usize,
    calls: usize,
    /// the function being computed declares the effect expand: in it the names of the forms over trees are forms
    fx: bool,
    /// T of the parameter (syn expr T) each argument of the call is given to
    tys: &'a [Option<Tree>],
}

type Env = Vec<(String, Val)>;

fn num(v: Val) -> Res<u64> {
    match v {
        Val::N(n) => Ok(n),
        _ => kind_err(),
    }
}
fn truth(v: Val) -> Res<bool> {
    match v {
        Val::B(b) => Ok(b),
        _ => kind_err(),
    }
}

/// The value of the body of the macro m, its parameters bound to vals.
fn call(m: &Macro, vals: Vec<Val>, cx: &mut Ctx) -> Res<Val> {
    let mut env: Env = vec![];
    let mut rest = vals.into_iter();
    for p in &m.params {
        let v = if p.1 >= 3 { Val::L(rest.by_ref().map(as_tree).collect()) } else { rest.next().unwrap() };
        env.push((p.0.clone(), v));
    }
    let fx = std::mem::replace(&mut cx.fx, true);
    let r = eval(&m.body, &mut env, cx, true);
    cx.fx = fx;
    r
}

/// The value of the body of the function (defn) f, its parameters bound to vals; a recur that leaves it is an error.
/// Does the definition f declare the effect expand?
fn declares_expand(f: &Tree) -> bool {
    field(f, ":eff").map_or(false, |e| e.items().iter().any(|x| x.is("expand")))
}

fn call_fn(f: &Tree, vals: Vec<Val>, cx: &mut Ctx) -> Res<Val> {
    let (params, body) = match (fn_params(f), field(f, ":body")) {
        (Some(p), Some(b)) if p.len() == vals.len() => (p, b),
        _ => return fn_err(),
    };
    let mut env: Env = params.into_iter().zip(vals).collect();
    let fx = std::mem::replace(&mut cx.fx, declares_expand(f));
    let r = match eval(body, &mut env, cx, true) {
        Err(Stop::Recur(_)) => fn_err(),
        r => r,
    };
    cx.fx = fx;
    r
}

/// Count a call or a turn of a loop.
fn count(cx: &mut Ctx) -> Res<()> {
    if cx.depth >= MAX_DEPTH || cx.calls >= MAX_CALLS {
        return eval_err(DEEP_ERR);
    }
    cx.calls += 1;
    Ok(())
}

/// The value of e, in the body of a macro or (fm) of a function the macro calls, whose forms are not checked
/// before: what is not of the language of functions computed at expansion is an error there.
fn eval(e: &Tree, env: &mut Env, cx: &mut Ctx, fm: bool) -> Res<Val> {
    let v = match e {
        Tree::Sym(s) if &**s == "true" => return Ok(Val::B(true)),
        Tree::Sym(s) if &**s == "false" => return Ok(Val::B(false)),
        Tree::Sym(s) => {
            if let Some(b) = env.iter().rev().find(|b| &*b.0 == &**s) {
                return Ok(b.1.clone());
            }
            // a constructor of an enum that takes nothing: option.none
            return match ctor_arity(s, cx.fns) {
                Some(0) if s.contains('.') => Ok(Val::R(s.to_string(), vec![])),
                _ => fn_err(),
            };
        }
        Tree::Int(n) if *n < 0 => return fn_err(),
        Tree::Int(n) => return if *n < NUM_MAX as i128 { Ok(Val::N(*n as u64)) } else { range_err() },
        Tree::List(v) if v.is_empty() => return Ok(Val::U),
        Tree::List(v) if v.first().map_or(false, |h| h.is_sym()) => v,
        _ => return fn_err(),
    };
    let h = e.head().unwrap();
    let n = v.len();
    // in a function a form's arity is checked by the types; the names of the forms over trees are forms only in
    // a function that declares the effect expand, elsewhere they are names of functions
    let arity_ok = match h {
        "quasi" | "quote" | "len" | "is-name" | "is-list" | "num" | "not" => n == 2,
        "at" | "drop" | "is-word" => n == 3,
        "fail" => n <= 2,
        "do" => n >= 2,
        "match" => n >= 3,
        _ => true,
    };
    let fn_named = fm && !cx.fx && TREE_WORDS.contains(&h);
    // quasi and len of a tree only in a function that declares expand (len of an array is not computed)
    let tree_form = h == "quasi" || h == "quote" || h == "len";
    if fm && (MACRO_FORMS.contains(&h) || !arity_ok || (tree_form && !cx.fx)) && !fn_named {
        return fn_err();
    }
    match h {
        "the" => return if n == 3 { eval(&v[2], env, cx, fm) } else { fn_err() },
        "recur" => {
            let mut vals = vec![];
            for a in &v[1..] {
                vals.push(eval(a, env, cx, fm)?);
            }
            return Err(Stop::Recur(vals));
        }
        "do" => {
            for a in &v[1..n - 1] {
                eval(a, env, cx, fm)?;
            }
            return eval(&v[n - 1], env, cx, fm);
        }
        "match" => {
            let x = eval(&v[1], env, cx, fm)?;
            for c in &v[2..] {
                let (p, body) = match c.as_list() {
                    Some(pb) if pb.len() == 2 => (&pb[0], &pb[1]),
                    _ => return fn_err(),
                };
                let base = env.len();
                let fns = cx.fns;
                match matches(p, &x, env, fns) {
                    Ok(true) => {
                        let r = eval(body, env, cx, fm);
                        env.truncate(base);
                        return r;
                    }
                    Ok(false) => env.truncate(base),
                    Err(e) => {
                        env.truncate(base);
                        return Err(e);
                    }
                }
            }
            return shape_err();
        }
        _ if PROOF_STEPS.contains(&h) => return Ok(Val::U),
        "obtain" if n == 4 => return eval(&v[3], env, cx, fm),
        "cast" | "cast%" if n == 3 => {
            let (bits, signed) = match int_type(&v[1]) {
                Some(t) => t,
                None => return fn_err(),
            };
            let x = num(eval(&v[2], env, cx, fm)?)?;
            // the numbers here are not negative and below 2 to the 40: a value that does not fit is out of range
            // for cast; cast% keeps the low bits, out of range if they make a negative number
            let top = if signed { bits - 1 } else { bits };
            let r = if h == "cast" || bits >= 64 { x } else { x & ((1u64 << bits) - 1) };
            return if top < 64 && r >> top != 0 { range_err() } else { Ok(Val::N(r)) };
        }
        "borrow" | "borrow!" if n == 4 => {
            let b = match v[2].s() {
                Some(b) => b.to_string(),
                None => return fn_err(),
            };
            let x = eval(&v[1], env, cx, fm)?;
            let fresh = !matches!(x, Val::P(..));
            let r = if fresh { Val::P(Rc::new(RefCell::new(x)), vec![]) } else { x };
            let base = env.len();
            env.push((b, r.clone()));
            let out = eval(&v[3], env, cx, fm);
            env.truncate(base);
            // a borrow! of a variable: what was written through the reference is its value now
            if let (true, true, Some(name), Val::P(c, _)) = (h == "borrow!", fresh, v[1].s(), &r) {
                if let Some(slot) = env.iter_mut().rev().find(|e| e.0 == name) {
                    slot.1 = c.borrow().clone();
                }
            }
            return out;
        }
        "deref" if n == 2 => {
            return match eval(&v[1], env, cx, fm)? {
                Val::P(c, path) => place_get(&c, &path),
                _ => kind_err(),
            };
        }
        "set!" if n == 3 => {
            let r = eval(&v[1], env, cx, fm)?;
            let x = eval(&v[2], env, cx, fm)?;
            return match r {
                Val::P(c, path) => place_set(&c, &path, x).map(|_| Val::U),
                _ => kind_err(),
            };
        }
        "." if n == 3 => {
            let f = v[2].s().unwrap_or("");
            let (c, path) = match eval(&v[1], env, cx, fm)? {
                Val::P(c, path) => (c, path),
                _ => return kind_err(),
            };
            let ctor = match place_get(&c, &path)? {
                Val::R(name, _) if !name.contains('.') => name,
                _ => return kind_err(),
            };
            let items = cx.fns.get(&ctor).and_then(type_items).map(|x| x.1).unwrap_or_default();
            return match items.iter().position(|x| x.0 == f) {
                Some(i) => {
                    let mut p2 = path.clone();
                    p2.push(i);
                    Ok(Val::P(c, p2))
                }
                None => kind_err(),
            };
        }
        "raise" if n == 2 => return Err(Stop::Raise(eval(&v[1], env, cx, fm)?)),
        "try" if n >= 3 => {
            let x = match eval(&v[1], env, cx, fm) {
                Err(Stop::Raise(x)) => x,
                r => return r,
            };
            // the first catch of the type of the value: (catch (e E) h)
            for c in &v[2..] {
                let (xe, body) = match c.as_list() {
                    Some(cv) if cv.len() == 3 && cv[0].is("catch") && cv[1].len() == 2 => (&cv[1], &cv[2]),
                    _ => return fn_err(),
                };
                if catches(xe.at(1), &x) {
                    let base = env.len();
                    env.push((xe.at(0).s().unwrap_or("").to_string(), x));
                    let r = eval(body, env, cx, fm);
                    env.truncate(base);
                    return r;
                }
            }
            return Err(Stop::Raise(x));
        }
        "loop" => {
            let binds: Vec<&Tree> = match v.get(1).and_then(|b| b.as_list()) {
                Some(b) if n >= 3 => b.iter().collect(),
                _ => return fn_err(),
            };
            let mut vals = vec![];
            for b in &binds {
                match b.as_list() {
                    Some(p) if p.len() == 2 && p[0].is_sym() => vals.push(eval(&p[1], env, cx, fm)?),
                    _ => return fn_err(),
                }
            }
            let base = env.len();
            for (b, x) in binds.iter().zip(vals) {
                env.push((b.at(0).s().unwrap().to_string(), x));
            }
            let r = loop {
                match eval(&v[n - 1], env, cx, fm) {
                    Err(Stop::Recur(nv)) => {
                        if nv.len() != binds.len() {
                            break fn_err();
                        }
                        if let Err(e) = count(cx) {
                            break Err(e);
                        }
                        for (j, x) in nv.into_iter().enumerate() {
                            env[base + j].1 = x;
                        }
                    }
                    r => break r,
                }
            };
            env.truncate(base);
            return r;
        }
        _ => {}
    }
    if !OPS.contains(&h) || fn_named {
        // a call of a function, or of a macro, which is the function of the same name (see as_fn): the arguments, then the body
        let fns = cx.fns;
        let mut vals = vec![];
        if let Some(k) = ctor_arity(h, fns) {
            // a value of a struct or of an enum: (point 1 2), (option.some x)
            if k != n - 1 {
                return fn_err();
            }
            for a in &v[1..] {
                vals.push(eval(a, env, cx, fm)?);
            }
            return Ok(Val::R(h.to_string(), vals));
        }
        let f = match fns.get(h) {
            Some(f) if f.head() == Some("defn") => f,
            _ => return fn_err(),
        };
        for a in &v[1..] {
            vals.push(eval(a, env, cx, fm)?);
        }
        count(cx)?;
        cx.depth += 1;
        let r = call_fn(f, vals, cx);
        cx.depth -= 1;
        return r;
    }
    match h {
        // (quote T): T as written: no unq in it, and its names are not made the expansion's own
        "quote" => Ok(Val::T(v[1].clone(), None)),
        "quasi" => {
            let mut out = template(&v[1], env, cx, fm)?;
            Ok(Val::T(out.remove(0), None))
        }
        "if" if n == 4 => {
            let c = truth(eval(&v[1], env, cx, fm)?)?;
            eval(&v[if c { 2 } else { 3 }], env, cx, fm)
        }
        "let" if n == 3 => {
            let binds = match v[1].as_list() {
                Some(b) => b,
                None => return fn_err(),
            };
            let base = env.len();
            let mut r = Ok(());
            for b in binds {
                match b.as_list() {
                    Some(p) if p.len() == 2 && p[0].is_sym() => match eval(&p[1], env, cx, fm) {
                        Ok(x) => env.push((p[0].s().unwrap().to_string(), x)),
                        Err(e) => {
                            r = Err(e);
                            break;
                        }
                    },
                    _ => {
                        r = fn_err();
                        break;
                    }
                }
            }
            let out = match r {
                Ok(()) => eval(&v[2], env, cx, fm),
                Err(e) => Err(e),
            };
            env.truncate(base);
            out
        }
        "fail" => Err(Stop::E(OpError {
            code: "E-MACRO-FAIL".to_string(),
            msg: match v.get(1) {
                Some(Tree::Str(s)) => s.to_string(),
                _ => "the macro does not take these arguments".to_string(),
            },
            extra: vec![],
        })),
        "len" => Ok(Val::N(elems(&eval(&v[1], env, cx, fm)?)?.len() as u64)),
        "at" => {
            let xs = elems(&eval(&v[1], env, cx, fm)?)?;
            let i = num(eval(&v[2], env, cx, fm)?)? as usize;
            xs.get(i).map(|t| Val::T(t.clone(), None)).map_or_else(shape_err, Ok)
        }
        "drop" => {
            let xs = elems(&eval(&v[1], env, cx, fm)?)?;
            let i = num(eval(&v[2], env, cx, fm)?)? as usize;
            if i > xs.len() {
                return shape_err();
            }
            Ok(Val::L(xs[i..].to_vec()))
        }
        "is-word" => {
            let w = match &v[2] {
                Tree::Sym(s) | Tree::Kw(s) => s.clone(),
                _ => return fn_err(),
            };
            match eval(&v[1], env, cx, fm)? {
                Val::T(Tree::Sym(s), _) | Val::T(Tree::Kw(s), _) => Ok(Val::B(s == w)),
                Val::T(..) => Ok(Val::B(false)),
                _ => kind_err(),
            }
        }
        "is-name" => match eval(&v[1], env, cx, fm)? {
            Val::T(t, _) => Ok(Val::B(is_name(&t))),
            _ => kind_err(),
        },
        "is-list" => match eval(&v[1], env, cx, fm)? {
            Val::T(t, _) => Ok(Val::B(t.is_list())),
            Val::L(_) => Ok(Val::B(true)),
            _ => kind_err(),
        },
        "num" => match eval(&v[1], env, cx, fm)? {
            Val::T(Tree::Int(n), _) if n >= 0 && n < NUM_MAX as i128 => Ok(Val::N(n as u64)),
            Val::T(..) => shape_err(),
            _ => kind_err(),
        },
        "not" if n == 2 => Ok(Val::B(!truth(eval(&v[1], env, cx, fm)?)?)),
        // and, or: as many as given, from the left, until one decides
        "and" | "or" => {
            let and = h == "and";
            for a in &v[1..] {
                if truth(eval(a, env, cx, fm)?)? != and {
                    return Ok(Val::B(!and));
                }
            }
            Ok(Val::B(and))
        }
        h if n == 3 && BIN_OPS.contains(&h) => {
            let a = eval(&v[1], env, cx, fm)?;
            let b = eval(&v[2], env, cx, fm)?;
            match (h, a, b) {
                ("=", Val::B(a), Val::B(b)) => Ok(Val::B(a == b)),
                ("!=", Val::B(a), Val::B(b)) => Ok(Val::B(a != b)),
                (h, a, b) => {
                    let (a, b) = (num(a)?, num(b)?);
                    let r = match h {
                        "=" => return Ok(Val::B(a == b)),
                        "!=" => return Ok(Val::B(a != b)),
                        "<" => return Ok(Val::B(a < b)),
                        "<=" => return Ok(Val::B(a <= b)),
                        ">" => return Ok(Val::B(a > b)),
                        ">=" => return Ok(Val::B(a >= b)),
                        "+" | "+%" => a + b,
                        "*" | "*%" => a.saturating_mul(b),
                        "-" | "-%" if a >= b => a - b,
                        "bit-and" => a & b,
                        "bit-or" => a | b,
                        "bit-xor" => a ^ b,
                        "shl" => ((a as u128) << (b % 64)).min(NUM_MAX as u128) as u64,
                        "shr" => a >> (b % 64),
                        "/" if b > 0 => a / b,
                        "mod" if b > 0 => a % b,
                        _ => return range_err(),
                    };
                    if r < NUM_MAX { Ok(Val::N(r)) } else { range_err() }
                }
            }
        }
        _ => fn_err(),
    }
}

/// The tree of a value put in an expansion: an argument given to a parameter (syn expr T), put in as it is, is
/// (the T arg), so that the types check it as the schema says.
fn out_tree(v: Val, cx: &Ctx) -> Tree {
    match v {
        Val::T(t, Some(j)) => match cx.tys.get(j) {
            Some(Some(ty)) => list(vec![sym("the"), ty.clone(), t]),
            _ => t,
        },
        v => as_tree(v),
    }
}

fn template(t: &Tree, env: &mut Env, cx: &mut Ctx, fm: bool) -> Res<Vec<Tree>> {
    Ok(match t {
        Tree::List(v) if t.head() == Some("unq") => vec![out_tree(eval(&v[1], env, cx, fm)?, cx)],
        Tree::List(v) if t.head() == Some("unq*") => elems(&eval(&v[1], env, cx, fm)?)?,
        Tree::List(v) if t.head() == Some(".") && v.len() == 3 => {
            let mut out = vec![v[0].clone()];
            out.extend(template(&v[1], env, cx, fm)?);
            out.push(v[2].clone());
            vec![list(out)]
        }
        Tree::List(v) => {
            let mut out = vec![];
            for c in v.iter() {
                out.extend(template(c, env, cx, fm)?);
            }
            vec![list(out)]
        }
        Tree::Sym(s) if !is_reserved(s) && !s.contains('.') && !s.starts_with('%') && !(cx.global)(s) => {
            vec![sym(&format!("{}%{}", s, cx.id))]
        }
        _ => vec![t.clone()],
    })
}

/// One pass: each call of a macro is replaced by the value of its body; the trees put in are not looked into
/// again in this pass. ids counts the expansions, and names each.
pub fn pass(t: &Tree, macros: &HashMap<String, Macro>, fns: &HashMap<String, Tree>, global: &dyn Fn(&str) -> bool, ids: &mut usize) -> Result<(Tree, bool), OpError> {
    let v = match t.as_list() {
        // a function with the effect expand is computed at expansion, as the body of a macro is: in it a macro is
        // called as a function, and its templates are data
        Some(_) if t.head() == Some("defn") && declares_expand(t) => return Ok((t.clone(), false)),
        Some(v) => v,
        None => return Ok((t.clone(), false)),
    };
    if let Some(m) = t.head().and_then(|h| macros.get(h)) {
        let args = &v[1..];
        let np = m.params.len();
        check_count(&m.params, args.len())?;
        let list_last = m.params.last().map_or(false, |p| p.1 >= 3);
        for (j, a) in args.iter().enumerate() {
            let k = if list_last && j + 1 >= np { m.params[np - 1].1 - 3 } else { m.params[j].1 };
            if k == 1 && !is_name(a) {
                return operr("E-MACRO-SYN", "expected a name for a (syn ident) parameter");
            }
        }
        let id = *ids;
        *ids += 1;
        let is_global = |s: &str| global(s) || macros.contains_key(s);
        // each argument given to a parameter (syn expr T): T (a list parameter has none)
        let tys: Vec<Option<Tree>> = (0..args.len()).map(|j| if j < np && m.params[j].1 < 3 { m.tys[j].clone() } else { None }).collect();
        let mut cx = Ctx { fns, global: &is_global, id, depth: 0, calls: 0, fx: false, tys: &tys };
        let vals = args.iter().enumerate().map(|(j, a)| Val::T(a.clone(), Some(j))).collect();
        return match call(m, vals, &mut cx) {
            Ok(v) => {
                let t = out_tree(v, &cx);
                Ok((match &m.out_ty { Some(ty) => list(vec![sym("the"), ty.clone(), t]), None => t }, true))
            }
            Err(Stop::E(e)) => Err(e),
            Err(Stop::Recur(_)) => unreachable!(),
            // the types let no error out of a macro (its effects are div and expand)
            Err(Stop::Raise(_)) => Err(OpError { code: "E-MACRO-EVAL".to_string(), msg: KIND_ERR.to_string(), extra: vec![] }),
        };
    }
    let mut changed = false;
    let mut out = vec![];
    for c in v {
        let (c2, ch) = pass(c, macros, fns, global, ids)?;
        changed |= ch;
        out.push(c2);
    }
    Ok((list(out), changed))
}

/// Expand until nothing is left to expand.
pub fn expand(t: &Tree, macros: &HashMap<String, Macro>, fns: &HashMap<String, Tree>, global: &dyn Fn(&str) -> bool, ids: &mut usize) -> Result<Tree, OpError> {
    let mut cur = t.clone();
    for _ in 0..MAX_PASSES {
        let (next, changed) = pass(&cur, macros, fns, global, ids)?;
        if !changed {
            return Ok(next);
        }
        cur = next;
    }
    operr("E-MACRO-DEPTH", "the expansion of macros does not end (64 passes)")
}
