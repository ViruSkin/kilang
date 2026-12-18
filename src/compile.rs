//! Native code generation with Cranelift: JIT (run) and object files (build).
//!
//! Ki ABI v0 (64-bit targets), on top of the platform C calling convention:
//!   parameters: one arena handle per :rgn parameter, then the :in parameters
//!               (scalars by value, aggregates by address, unit omitted),
//!               then ret_out (address for the result) if the result is an aggregate
//!               or the function can fail, then err_out if the function can fail;
//!   result:     infallible - the scalar result, if any;
//!               fallible   - i32 tag: 0 = ok, k = k-th (err T) of :eff in declaration order,
//!                            with the error value written to err_out.
//! Contracts are not proven yet, so arithmetic overflow, array bounds, division and
//! checked casts are verified at run time and abort.
use crate::check::{decl_of, sig_of, CallRec, Checked, Target};
use crate::ops::{operr, OpError, Session};
use crate::tree::*;
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{types, AbiParam, Block, InstBuilder, MemFlagsData, Signature, StackSlotData, StackSlotKind, TrapCode, Type, Value};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{default_libcall_names, DataDescription, FuncId, Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

type Res<T> = Result<T, String>;
type Sub = HashMap<String, Tree>;
const PTR: Type = types::I64;

const A_OVERFLOW: i64 = 1;
const A_BOUNDS: i64 = 2;
const A_DIV: i64 = 3;
const A_CAST: i64 = 4;
const A_MATCH: i64 = 5;

// ---- types and layout --------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Debug)]
enum Rep {
    Unit,
    S(Type),
    /// size, alignment
    M(u32, u32),
}

fn subst(t: &Tree, m: &Sub) -> Tree {
    match t {
        Tree::Sym(n) => m.get(&**n).cloned().unwrap_or_else(|| t.clone()),
        Tree::List(v) => list(v.iter().map(|x| subst(x, m)).collect()),
        _ => t.clone(),
    }
}

/// user type -> (hash, type arguments)
fn user(t: &Tree) -> Option<(String, Vec<Tree>)> {
    match t {
        Tree::Ref(r) => Some((r.hash.clone(), vec![])),
        Tree::List(v) if !v.is_empty() => v[0].rf().map(|r| (r.hash.clone(), v[1..].to_vec())),
        _ => None,
    }
}

fn prim(n: &str) -> Option<(Type, bool)> {
    Some(match n {
        "bool" | "u8" => (types::I8, false),
        "i8" => (types::I8, true),
        "u16" => (types::I16, false),
        "i16" => (types::I16, true),
        "u32" => (types::I32, false),
        "i32" => (types::I32, true),
        "u64" => (types::I64, false),
        "i64" => (types::I64, true),
        "f32" => (types::F32, false),
        "f64" => (types::F64, false),
        _ => return None,
    })
}

fn round(x: u32, a: u32) -> u32 {
    (x + a - 1) / a * a
}

fn unsized_ty(t: &Tree) -> bool {
    t.is("str") || t.head() == Some("arr")
}

struct Tys<'a>(&'a crate::store::Store);

impl<'a> Tys<'a> {
    fn rep(&self, t: &Tree) -> Res<Rep> {
        if let Some(n) = t.s() {
            if let Some((ty, _)) = prim(n) {
                return Ok(Rep::S(ty));
            }
            return match n {
                "unit" | "oom" | "never" => Ok(Rep::Unit),
                "?" => Err("a type could not be inferred here; add an annotation".to_string()),
                _ => Err(format!("type {} has no run-time representation", n)),
            };
        }
        match t.head() {
            Some("&") | Some("&!") => return Ok(if unsized_ty(t.at(2)) { Rep::M(16, 8) } else { Rep::S(PTR) }),
            Some("own") => return Ok(Rep::S(PTR)),
            // an array as a field of a struct: the pair {ptr, len} of the array, which lies elsewhere in the region
            Some("arr") => return Ok(Rep::M(16, 8)),
            // a function value is the address of code
            Some("->") => return Ok(Rep::S(PTR)),
            _ => {}
        }
        if let Some((h, args)) = user(t) {
            let d = decl_of(self.0, &h).ok_or("not a type")?;
            let (size, align) = if d.kind == "struct" { let l = self.fields_of(&h, &args, None)?; (l.1, l.2) } else { self.enum_layout(&h, &args)? };
            return Ok(Rep::M(size.max(1), align));
        }
        Err(format!("type {} has no run-time representation", show(t, None, false)))
    }

    fn size_align(&self, t: &Tree) -> Res<(u32, u32)> {
        Ok(match self.rep(t)? {
            Rep::Unit => (0, 1),
            Rep::S(ty) => (ty.bytes(), ty.bytes()),
            Rep::M(s, a) => (s, a),
        })
    }

    fn item_types(&self, h: &str, args: &[Tree], ctor: Option<&str>) -> Res<Vec<Tree>> {
        let d = decl_of(self.0, h).ok_or("not a type")?;
        let m: Sub = d.gen_names().into_iter().zip(args.iter().cloned()).collect();
        Ok(match ctor {
            None => d.items.iter().map(|x| subst(&x.1[0], &m)).collect(),
            Some(c) => d.items.iter().find(|x| x.0 == c).ok_or("no such constructor")?.1.iter().map(|x| subst(x, &m)).collect(),
        })
    }

    /// struct fields, or the fields of one enum constructor laid out from start -> ([(offset, type)], size, align)
    fn fields_of(&self, h: &str, args: &[Tree], ctor: Option<(&str, u32)>) -> Res<(Vec<(u32, Tree)>, u32, u32)> {
        let tys = self.item_types(h, args, ctor.map(|c| c.0))?;
        let (mut off, mut align, mut out) = (ctor.map_or(0, |c| c.1), 1, vec![]);
        for t in tys {
            let (s, a) = self.size_align(&t)?;
            off = round(off, a);
            out.push((off, t));
            off += s;
            align = align.max(a);
        }
        Ok((out, round(off, align), align))
    }

    /// -> (size, align); the tag is an i32 at offset 0, payloads start at payload_off()
    fn enum_layout(&self, h: &str, args: &[Tree]) -> Res<(u32, u32)> {
        let d = decl_of(self.0, h).ok_or("not a type")?;
        let start = self.payload_off(h, args)?;
        let (mut size, mut align) = (4, 4);
        for (c, _) in &d.items {
            let (_, s, a) = self.fields_of(h, args, Some((c, start)))?;
            size = size.max(s);
            align = align.max(a);
        }
        Ok((round(size, align), align))
    }

    fn payload_off(&self, h: &str, args: &[Tree]) -> Res<u32> {
        let d = decl_of(self.0, h).ok_or("not a type")?;
        let mut align = 4;
        for (c, _) in &d.items {
            for t in self.item_types(h, args, Some(c))? {
                align = align.max(self.size_align(&t)?.1);
            }
        }
        Ok(round(4, align))
    }
}

/// Calling convention of one function instance.
#[derive(Clone)]
struct Abi {
    rgns: usize,
    params: Vec<Tree>,
    ret: Tree,
    /// error types, in declaration order; the tag of errs[k] is k + 1
    errs: Vec<Tree>,
}

/// :pre of a function called through a value cannot be proved where the call stands, so it is computed when the
/// program runs, and the program stops if it does not hold. What can be computed: comparisons under and, or, not,
/// of numbers that are not negative, parameters of an unsigned type, (len a) and (deref (. p f)) for an unsigned
/// field, where a is a parameter that is a reference to an array or a str, or an array field (. p f), and p a
/// parameter that is a reference to a struct; and a defspec applied to such parameters and fields, whose body is
/// such a condition of its own parameters and applies no defspec in turn.
#[derive(Clone, Debug)]
pub enum PArg {
    Par(usize),
    Fld(usize, String),
}
#[derive(Clone, Debug)]
pub enum PTerm {
    Lit(u64),
    Par(usize),
    Len(PArg),
    Fld(usize, String),
}
#[derive(Clone, Debug)]
pub enum PCond {
    Lit(bool),
    And(Vec<PCond>),
    Or(Vec<PCond>),
    Not(Box<PCond>),
    Cmp(String, PTerm, PTerm),
}

fn uint(t: &Tree) -> bool {
    matches!(t.s(), Some("u8") | Some("u16") | Some("u32") | Some("u64"))
}

/// the type of field f of the struct that pt is a reference to, and its offset
fn pfield(store: &crate::store::Store, pt: &Tree, f: &str) -> Option<(u32, Tree)> {
    if !pt.head_in(&["&", "&!"]) {
        return None;
    }
    let (h, args) = user(pt.at(2))?;
    let d = decl_of(store, &h)?;
    if d.kind != "struct" {
        return None;
    }
    let idx = d.items.iter().position(|x| x.0 == f)?;
    Tys(store).fields_of(&h, &args, None).ok()?.0.get(idx).cloned()
}

fn parg(e: &Tree, env: &[(String, PArg)]) -> Option<PArg> {
    if let Some(n) = e.s() {
        return env.iter().find(|x| x.0 == n).map(|x| x.1.clone());
    }
    if e.head() == Some(".") && e.len() == 3 {
        if let (Some(PArg::Par(i)), Some(f)) = (parg(e.at(1), env), e.at(2).s()) {
            return Some(PArg::Fld(i, f.to_string()));
        }
    }
    None
}

fn pterm(store: &crate::store::Store, params: &[Tree], e: &Tree, env: &[(String, PArg)]) -> Option<PTerm> {
    if let Tree::Int(n) = e {
        return u64::try_from(*n).ok().map(PTerm::Lit);
    }
    if e.s().is_some() {
        return match parg(e, env)? {
            PArg::Par(i) if uint(params.get(i)?) => Some(PTerm::Par(i)),
            _ => None,
        };
    }
    if e.len() != 2 {
        return None;
    }
    match (e.head()?, parg(e.at(1), env)?) {
        ("len", PArg::Par(i)) => {
            let t = params.get(i)?;
            (t.head_in(&["&", "&!"]) && unsized_ty(t.at(2))).then_some(PTerm::Len(PArg::Par(i)))
        }
        ("len", PArg::Fld(i, f)) => (pfield(store, params.get(i)?, &f)?.1.head() == Some("arr")).then_some(PTerm::Len(PArg::Fld(i, f))),
        ("deref", PArg::Fld(i, f)) => uint(&pfield(store, params.get(i)?, &f)?.1).then_some(PTerm::Fld(i, f)),
        _ => None,
    }
}

fn pcond(store: &crate::store::Store, params: &[Tree], e: &Tree, env: &[(String, PArg)], deep: bool) -> Option<PCond> {
    match e.s() {
        Some("true") => return Some(PCond::Lit(true)),
        Some("false") => return Some(PCond::Lit(false)),
        _ => {}
    }
    let v = e.items();
    let rest = |v: &[Tree]| v[1..].iter().map(|x| pcond(store, params, x, env, deep)).collect::<Option<Vec<PCond>>>();
    match e.head() {
        Some("and") => return rest(v).map(PCond::And),
        Some("or") => return rest(v).map(PCond::Or),
        Some("not") if v.len() == 2 => return pcond(store, params, &v[1], env, deep).map(|c| PCond::Not(Box::new(c))),
        Some(op) if ["=", "!=", "<", "<=", ">", ">="].contains(&op) && v.len() == 3 => {
            return Some(PCond::Cmp(op.to_string(), pterm(store, params, &v[1], env)?, pterm(store, params, &v[2], env)?));
        }
        _ => {}
    }
    let r = v.first()?.rf()?;
    let t = store.objects.get(&r.hash)?;
    if deep || r.member.is_some() || t.head() != Some("defspec") {
        return None;
    }
    let f = fields(t);
    let ins = f.get(":in")?.0.items();
    if ins.len() != v.len() - 1 {
        return None;
    }
    let mut env2 = vec![];
    for (prm, a) in ins.iter().zip(&v[1..]) {
        env2.push((prm.at(0).s()?.to_string(), parg(a, env)?));
    }
    pcond(store, params, f.get(":body")?.0, &env2, true)
}

/// What to compute for :pre of the function with these parameters; None if it cannot be computed.
pub fn pre_plan(store: &crate::store::Store, pnames: &[String], params: &[Tree], pre: &Tree) -> Option<PCond> {
    let env: Vec<(String, PArg)> = pnames.iter().enumerate().map(|(i, n)| (n.clone(), PArg::Par(i))).collect();
    pcond(store, params, pre, &env, false)
}

fn pterm_code(b: &mut FunctionBuilder, store: &crate::store::Store, params: &[Tree], vals: &[Option<Value>], t: &PTerm) -> Res<Value> {
    let val = |i: usize| vals.get(i).copied().flatten().ok_or("internal: :pre names a parameter without a value".to_string());
    let off = |i: usize, f: &str| pfield(store, &params[i], f).ok_or("internal: no such field".to_string());
    let wide = |b: &mut FunctionBuilder, v: Value, ty: Type| if ty == types::I64 { v } else { b.ins().uextend(types::I64, v) };
    Ok(match t {
        PTerm::Lit(n) => b.ins().iconst(types::I64, *n as i64),
        PTerm::Par(i) => {
            let ty = prim(params[*i].s().unwrap_or("")).ok_or("internal: not a number")?.0;
            let v = val(*i)?;
            wide(b, v, ty)
        }
        PTerm::Len(PArg::Par(i)) => {
            let v = val(*i)?;
            b.ins().load(types::I64, MemFlagsData::new(), v, 8)
        }
        PTerm::Len(PArg::Fld(i, f)) => {
            let v = val(*i)?;
            b.ins().load(types::I64, MemFlagsData::new(), v, off(*i, f)?.0 as i32 + 8)
        }
        PTerm::Fld(i, f) => {
            let (o, ft) = off(*i, f)?;
            let ty = prim(ft.s().unwrap_or("")).ok_or("internal: not a number")?.0;
            let v = val(*i)?;
            let x = b.ins().load(ty, MemFlagsData::new(), v, o as i32);
            wide(b, x, ty)
        }
    })
}

fn pcond_code(b: &mut FunctionBuilder, store: &crate::store::Store, params: &[Tree], vals: &[Option<Value>], c: &PCond) -> Res<Value> {
    Ok(match c {
        PCond::Lit(x) => b.ins().iconst(types::I8, *x as i64),
        PCond::And(v) | PCond::Or(v) => {
            let mut acc = b.ins().iconst(types::I8, matches!(c, PCond::And(_)) as i64);
            for x in v {
                let y = pcond_code(b, store, params, vals, x)?;
                acc = if matches!(c, PCond::And(_)) { b.ins().band(acc, y) } else { b.ins().bor(acc, y) };
            }
            acc
        }
        PCond::Not(x) => {
            let y = pcond_code(b, store, params, vals, x)?;
            b.ins().bxor_imm_u(y, 1)
        }
        PCond::Cmp(op, l, r) => {
            let (x, y) = (pterm_code(b, store, params, vals, l)?, pterm_code(b, store, params, vals, r)?);
            let cc = match &op[..] {
                "=" => IntCC::Equal,
                "!=" => IntCC::NotEqual,
                "<" => IntCC::UnsignedLessThan,
                "<=" => IntCC::UnsignedLessThanOrEqual,
                ">" => IntCC::UnsignedGreaterThan,
                _ => IntCC::UnsignedGreaterThanOrEqual,
            };
            b.ins().icmp(cc, x, y)
        }
    })
}

fn has_pre(s: &Session, h: &str) -> bool {
    fields(&s.store.objects[h]).has(":pre")
}

fn err_types(effs: &[Tree], m: &Sub) -> Vec<Tree> {
    effs.iter().filter(|e| e.head() == Some("err")).map(|e| subst(e.at(1), m)).collect()
}

fn same_ty(a: &Tree, b: &Tree) -> bool {
    fn norm(t: &Tree) -> Tree {
        match t {
            Tree::List(v) if v.len() == 1 && v[0].rf().is_some() => v[0].clone(),
            Tree::List(v) => list(v.iter().map(norm).collect()),
            _ => t.clone(),
        }
    }
    norm(a) == norm(b)
}

// ---- code generator state ------------------------------------------------------

pub struct Gen<M: Module> {
    m: M,
    insts: HashMap<String, FuncId>,
    rt: HashMap<String, FuncId>,
    queue: Vec<(FuncId, String, Sub, bool)>,
    ir: Vec<String>,
    strings: usize,
}

impl<M: Module> Gen<M> {
    fn new(m: M) -> Gen<M> {
        Gen { m, insts: HashMap::new(), rt: HashMap::new(), queue: vec![], ir: vec![], strings: 0 }
    }

    fn tys_rep(&self, s: &Session, t: &Tree) -> Res<Rep> {
        Tys(&s.store).rep(t)
    }

    fn signature(&self, tys: &Tys, abi: &Abi) -> Res<Signature> {
        let mut sig = self.m.make_signature();
        for _ in 0..abi.rgns {
            sig.params.push(AbiParam::new(PTR));
        }
        for p in &abi.params {
            match tys.rep(p)? {
                Rep::Unit => {}
                Rep::S(t) => sig.params.push(AbiParam::new(t)),
                Rep::M(..) => sig.params.push(AbiParam::new(PTR)),
            }
        }
        let ret = tys.rep(&abi.ret)?;
        let fallible = !abi.errs.is_empty();
        if matches!(ret, Rep::M(..)) || (fallible && ret != Rep::Unit) {
            sig.params.push(AbiParam::new(PTR));
        }
        if fallible {
            sig.params.push(AbiParam::new(PTR));
            sig.returns.push(AbiParam::new(types::I32));
        } else if let Rep::S(t) = ret {
            sig.returns.push(AbiParam::new(t));
        }
        Ok(sig)
    }

    fn runtime(&mut self, name: &str, params: &[Type], ret: Option<Type>) -> Res<FuncId> {
        if let Some(id) = self.rt.get(name) {
            return Ok(*id);
        }
        let mut sig = self.m.make_signature();
        sig.params.extend(params.iter().map(|t| AbiParam::new(*t)));
        sig.returns.extend(ret.iter().map(|t| AbiParam::new(*t)));
        let id = self.m.declare_function(name, Linkage::Import, &sig).map_err(|e| e.to_string())?;
        self.rt.insert(name.to_string(), id);
        Ok(id)
    }

    /// The function for (definition, type arguments); queued for compilation when new.
    /// trust: the caller has proved :pre, so the checks proved under it are left out.
    fn instance(&mut self, s: &Session, h: &str, gens: &[Tree], export: Option<&str>, trust: bool) -> Res<FuncId> {
        let key = format!("{}{}{}", h, if trust { "" } else { " defensive" }, gens.iter().map(|g| format!(" {}", show(g, None, true))).collect::<String>());
        if let Some(id) = self.insts.get(&key) {
            return Ok(*id);
        }
        let tree = &s.store.objects[h];
        let sig = sig_of(&s.store, h);
        if sig.gen.len() != gens.len() {
            return Err("wrong number of type arguments".to_string());
        }
        if sig.eff.iter().any(|e| e.is("expand")) {
            return Err("a function with the effect expand is computed only when macros are expanded: it has no code".to_string());
        }
        let sub: Sub = sig.gen.iter().map(|g| g.0.clone()).zip(gens.iter().cloned()).collect();
        let abi = Abi { rgns: sig.rgn.len(), params: sig.params.iter().map(|p| subst(p, &sub)).collect(), ret: subst(&sig.out, &sub), errs: err_types(&sig.eff, &sub) };
        let clsig = self.signature(&Tys(&s.store), &abi)?;
        let label = tree.at(1).s().unwrap_or("").replace(|c: char| !c.is_ascii_alphanumeric(), "_");
        let id = if tree.head() == Some("extern") {
            if !gens.is_empty() {
                return Err("generic extern functions are not supported".to_string());
            }
            self.m.declare_function(&format!("ki_{}", label), Linkage::Import, &clsig)
        } else if let Some(name) = export {
            self.m.declare_function(name, Linkage::Export, &clsig)
        } else {
            self.m.declare_function(&format!("ki_{}_{}_{}", label, &h[..10], self.insts.len()), Linkage::Local, &clsig)
        }.map_err(|e| e.to_string())?;
        self.insts.insert(key, id);
        if tree.head() != Some("extern") {
            self.queue.push((id, h.to_string(), sub, trust));
        }
        Ok(id)
    }

    /// The function a value of (definition, type arguments) points to. A value does not know the regions of
    /// the function, nor the order in which it declares its errors: this one takes no region handles
    /// (the function gets null ones: a function used as a value may not allocate in them), computes :pre
    /// of the function and stops the program if it does not hold, calls the function, and turns the tag of
    /// an error into its number among the error types in the order of their text.
    fn fn_value(&mut self, s: &Session, h: &str, gens: &[Tree]) -> Res<FuncId> {
        let key = format!("{} value{}", h, gens.iter().map(|g| format!(" {}", show(g, None, true))).collect::<String>());
        if let Some(id) = self.insts.get(&key) {
            return Ok(*id);
        }
        let target = self.instance(s, h, gens, None, true)?;
        let sig = sig_of(&s.store, h);
        let plan = match fields(&s.store.objects[h]).get(":pre") {
            Some((pre, _)) => Some(pre_plan(&s.store, &sig.pnames, &sig.params, pre).ok_or("a function whose :pre cannot be computed when the program runs cannot be used as a value")?),
            None => None,
        };
        let stop = self.runtime("ki_abort", &[types::I32], None)?;
        if sig.eff.iter().any(|e| e.head() == Some("alloc")) {
            return Err("a function that allocates in a region of its caller cannot be used as a value yet".to_string());
        }
        let sub: Sub = sig.gen.iter().map(|g| g.0.clone()).zip(gens.iter().cloned()).collect();
        let errs = err_types(&sig.eff, &sub);
        let mut canon = errs.clone();
        canon.sort_by_key(|x| show(x, None, true));
        let abi = Abi { rgns: 0, params: sig.params.iter().map(|p| subst(p, &sub)).collect(), ret: subst(&sig.out, &sub), errs: canon.clone() };
        let vsig = self.signature(&Tys(&s.store), &abi)?;
        let id = self.m.declare_anonymous_function(&vsig).map_err(|e| e.to_string())?;
        let mut ctx = self.m.make_context();
        ctx.func.signature = vsig;
        let mut fctx = FunctionBuilderContext::new();
        {
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            if let Some(plan) = &plan {
                let ps = b.block_params(entry).to_vec();
                let (mut vals, mut k) = (vec![], 0);
                for t in &abi.params {
                    vals.push(if self.tys_rep(s, t)? == Rep::Unit { None } else { k += 1; ps.get(k - 1).copied() });
                }
                let ok = pcond_code(&mut b, &s.store, &abi.params, &vals, plan)?;
                let (fail, cont) = (b.create_block(), b.create_block());
                b.set_cold_block(fail);
                b.ins().brif(ok, cont, &[], fail, &[]);
                b.switch_to_block(fail);
                let fr = self.m.declare_func_in_func(stop, b.func);
                let c = b.ins().iconst(types::I32, 7);
                b.ins().call(fr, &[c]);
                b.ins().trap(TrapCode::unwrap_user(1));
                b.switch_to_block(cont);
            }
            let mut cl = vec![];
            for _ in &sig.rgn {
                cl.push(b.ins().iconst(PTR, 0));
            }
            cl.extend(b.block_params(entry).iter().copied());
            let fr = self.m.declare_func_in_func(target, b.func);
            let call = b.ins().call(fr, &cl);
            let res = b.inst_results(call).first().copied();
            match res {
                Some(tag) if !errs.is_empty() => {
                    let mut out = b.ins().iconst(types::I32, 0);
                    for (k, et) in errs.iter().enumerate() {
                        let pos = canon.iter().position(|x| x == et).unwrap_or(k) as i64 + 1;
                        let is = b.ins().icmp_imm_s(IntCC::Equal, tag, k as i64 + 1);
                        let v = b.ins().iconst(types::I32, pos);
                        out = b.ins().select(is, v, out);
                    }
                    b.ins().return_(&[out]);
                }
                Some(x) => {
                    b.ins().return_(&[x]);
                }
                None => {
                    b.ins().return_(&[]);
                }
            }
            b.seal_all_blocks();
            let cfg = self.m.target_config();
            b.finalize(cfg);
        }
        self.m.define_function(id, &mut ctx).map_err(|e| format!("code generation failed: {:?}", e))?;
        self.insts.insert(key, id);
        Ok(id)
    }

    /// Compile everything that was requested.
    fn drain(&mut self, s: &mut Session, want_ir: bool) -> Res<()> {
        let mut fctx = FunctionBuilderContext::new();
        while let Some((id, h, sub, trust)) = self.queue.pop() {
            let safe = if trust { crate::verify::prove(s, &h).proved.clone() } else { HashSet::new() };
            let ck = s.check(&h);
            if ck.status != "checked" {
                return Err(format!("definition #{} is a draft and cannot be compiled", &h[..10]));
            }
            let tree = s.store.objects[&h].clone();
            let sig = sig_of(&s.store, &h);
            let abi = Abi { rgns: sig.rgn.len(), params: sig.params.iter().map(|p| subst(p, &sub)).collect(), ret: subst(&sig.out, &sub), errs: err_types(&sig.eff, &sub) };
            let mut ctx = self.m.make_context();
            ctx.func.signature = self.signature(&Tys(&s.store), &abi)?;
            {
                let b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
                let mut fx = Fx {
                    g: self, s, b, ck, tree: tree.clone(), sub, abi, id, hash: h.clone(), trust, safe, elide: false,
                    env: vec![], regions: vec![], active: vec![], handlers: vec![], loops: vec![],
                    ret_out: None, err_out: None, diverged: false,
                };
                fx.function().map_err(|e| format!("{} (in {})", e, tree.at(1).s().unwrap_or("?")))?;
                let cfg = fx.g.m.target_config();
                fx.b.finalize(cfg);
            }
            if want_ir {
                self.ir.push(ctx.func.display().to_string());
            }
            self.m.define_function(id, &mut ctx).map_err(|e| format!("code generation failed: {:?}", e))?;
            self.m.clear_context(&mut ctx);
        }
        Ok(())
    }
}

#[derive(Clone)]
enum Slot {
    Unit,
    S(Variable, Type),
    M(Value),
}

#[derive(Clone, Copy, Debug)]
enum V {
    Unit,
    S(Value),
    /// address of a read-only view of an aggregate
    M(Value),
}

struct Handler {
    /// (error type, block, payload slot address)
    catches: Vec<(Tree, Block, Value)>,
    regions: usize,
}

struct LoopCx {
    header: Block,
    vars: Vec<(Slot, Tree)>,
}

struct Fx<'a, 's, M: Module> {
    g: &'a mut Gen<M>,
    s: &'s Session,
    b: FunctionBuilder<'a>,
    ck: Rc<Checked>,
    tree: Tree,
    sub: Sub,
    abi: Abi,
    id: FuncId,
    hash: String,
    /// :pre is known to hold, and these checks and call preconditions are proved under it
    trust: bool,
    safe: HashSet<Path>,
    /// the run-time check being emitted is proved unnecessary
    elide: bool,
    env: Vec<(String, Slot, Tree)>,
    regions: Vec<(String, Value)>,
    /// arena handles to free when leaving, innermost last
    active: Vec<Value>,
    handlers: Vec<Handler>,
    loops: Vec<LoopCx>,
    ret_out: Option<Value>,
    err_out: Option<Value>,
    diverged: bool,
}

impl<'a, 's, M: Module> Fx<'a, 's, M> {
    fn tys(&self) -> Tys<'s> {
        Tys(&self.s.store)
    }
    fn ty_at(&self, p: &[usize]) -> Res<Tree> {
        self.ck.types.get(p).map(|t| subst(t, &self.sub)).ok_or_else(|| "internal: untyped node".to_string())
    }
    fn rep(&self, t: &Tree) -> Res<Rep> {
        self.tys().rep(t)
    }

    // ---- emission helpers ----
    fn flags(&self) -> MemFlagsData {
        MemFlagsData::new()
    }
    fn iconst(&mut self, ty: Type, x: i64) -> Value {
        self.b.ins().iconst(ty, x)
    }
    fn slot(&mut self, size: u32, align: u32) -> Value {
        let shift = align.max(1).trailing_zeros() as u8;
        let ss = self.b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, size.max(1), shift));
        self.b.ins().stack_addr(PTR, ss, 0)
    }
    fn copy(&mut self, dst: Value, src: Value, size: u32) {
        let (mut off, f) = (0u32, self.flags());
        for (ty, n) in [(types::I64, 8), (types::I32, 4), (types::I16, 2), (types::I8, 1)] {
            while size - off >= n {
                let x = self.b.ins().load(ty, f, src, off as i32);
                self.b.ins().store(f, x, dst, off as i32);
                off += n;
            }
        }
    }
    fn store_v(&mut self, v: V, t: &Tree, addr: Value, off: u32) -> Res<()> {
        match self.rep(t)? {
            Rep::Unit => {}
            Rep::S(ty) => {
                let x = self.scalar(v, ty);
                let f = self.flags();
                self.b.ins().store(f, x, addr, off as i32);
            }
            Rep::M(size, _) => {
                let src = self.mem(v, t)?;
                let dst = if off == 0 { addr } else { self.b.ins().iadd_imm_s(addr, off as i64) };
                self.copy(dst, src, size);
            }
        }
        Ok(())
    }
    fn load_v(&mut self, t: &Tree, addr: Value, off: u32) -> Res<V> {
        Ok(match self.rep(t)? {
            Rep::Unit => V::Unit,
            Rep::S(ty) => {
                let f = self.flags();
                V::S(self.b.ins().load(ty, f, addr, off as i32))
            }
            Rep::M(..) => V::M(if off == 0 { addr } else { self.b.ins().iadd_imm_s(addr, off as i64) }),
        })
    }
    /// A value produced after a diverging expression is never used; give it a harmless shape.
    fn scalar(&mut self, v: V, ty: Type) -> Value {
        match v {
            V::S(x) => x,
            _ => {
                if ty == types::F32 {
                    self.b.ins().f32const(0.0)
                } else if ty == types::F64 {
                    self.b.ins().f64const(0.0)
                } else {
                    self.iconst(ty, 0)
                }
            }
        }
    }
    fn mem(&mut self, v: V, t: &Tree) -> Res<Value> {
        Ok(match v {
            V::M(a) => a,
            _ => {
                let (s, a) = self.tys().size_align(t)?;
                self.slot(s, a)
            }
        })
    }
    /// Own copy of a value in a fresh stack slot (aggregates) - bindings never alias.
    fn owned(&mut self, v: V, t: &Tree) -> Res<V> {
        Ok(match (v, self.rep(t)?) {
            (V::M(src), Rep::M(size, align)) => {
                let dst = self.slot(size, align);
                self.copy(dst, src, size);
                V::M(dst)
            }
            (v, _) => v,
        })
    }
    fn rt_call(&mut self, name: &str, params: &[Type], ret: Option<Type>, args: &[Value]) -> Res<Option<Value>> {
        let id = self.g.runtime(name, params, ret)?;
        let fr = self.g.m.declare_func_in_func(id, self.b.func);
        let call = self.b.ins().call(fr, args);
        Ok(self.b.inst_results(call).first().copied())
    }
    fn new_block(&mut self) -> Block {
        self.b.create_block()
    }
    fn goto(&mut self, blk: Block) {
        self.b.switch_to_block(blk);
        self.diverged = false;
    }
    fn jump(&mut self, blk: Block) {
        self.b.ins().jump(blk, &[]);
    }
    fn branch(&mut self, c: Value, yes: Block, no: Block) {
        self.b.ins().brif(c, yes, &[], no, &[]);
    }
    /// After a terminator: continue emitting into a block nobody jumps to.
    fn dead(&mut self) {
        let blk = self.new_block();
        self.b.switch_to_block(blk);
        self.diverged = true;
    }
    fn abort_if(&mut self, bad: Value, code: i64) -> Res<()> {
        if self.elide {
            return Ok(());
        }
        let (fail, cont) = (self.new_block(), self.new_block());
        self.b.set_cold_block(fail);
        self.branch(bad, fail, cont);
        self.b.switch_to_block(fail);
        self.abort(code)?;
        self.b.switch_to_block(cont);
        Ok(())
    }
    fn abort(&mut self, code: i64) -> Res<()> {
        let c = self.iconst(types::I32, code);
        self.rt_call("ki_abort", &[types::I32], None, &[c])?;
        self.b.ins().trap(TrapCode::unwrap_user(1));
        Ok(())
    }

    fn lookup(&self, name: &str) -> Option<Slot> {
        self.env.iter().rev().find(|x| x.0 == name).map(|x| x.1.clone())
    }
    fn bind(&mut self, name: &str, v: V, t: &Tree) -> Res<()> {
        let slot = match self.rep(t)? {
            Rep::Unit => Slot::Unit,
            Rep::S(ty) => {
                let var = self.b.declare_var(ty);
                let x = self.scalar(v, ty);
                self.b.def_var(var, x);
                Slot::S(var, ty)
            }
            Rep::M(..) => match self.owned(v, t)? {
                V::M(a) => Slot::M(a),
                _ => Slot::M(self.mem(V::Unit, t)?),
            },
        };
        self.env.push((name.to_string(), slot, t.clone()));
        Ok(())
    }
    fn region(&mut self, r: &Tree) -> Value {
        let name = r.s().unwrap_or("");
        match self.regions.iter().rev().find(|x| x.0 == name) {
            Some(x) => x.1,
            None => self.iconst(PTR, 0),
        }
    }
    fn free_regions(&mut self, down_to: usize) -> Res<()> {
        for i in (down_to..self.active.len()).rev() {
            let h = self.active[i];
            self.rt_call("ki_region_free", &[PTR], None, &[h])?;
        }
        Ok(())
    }

    // ---- function ----
    fn function(&mut self) -> Res<()> {
        let f = fields(&self.tree);
        let entry = self.new_block();
        self.b.append_block_params_for_function_params(entry);
        self.b.switch_to_block(entry);
        let params: Vec<Value> = self.b.block_params(entry).to_vec();
        let mut k = 0;
        if let Some((v, _)) = f.get(":rgn") {
            for r in v.items() {
                self.regions.push((r.s().unwrap_or("").to_string(), params[k]));
                k += 1;
            }
        }
        let ins = f.get(":in").map(|x| x.0.items().to_vec()).unwrap_or_default();
        for (prm, t) in ins.iter().zip(self.abi.params.clone().iter()) {
            let v = match self.rep(t)? {
                Rep::Unit => V::Unit,
                Rep::S(_) => {
                    k += 1;
                    V::S(params[k - 1])
                }
                Rep::M(..) => {
                    k += 1;
                    V::M(params[k - 1])
                }
            };
            self.bind(prm.at(0).s().unwrap_or(""), v, t)?;
        }
        let ret = self.rep(&self.abi.ret.clone())?;
        let fallible = !self.abi.errs.is_empty();
        if matches!(ret, Rep::M(..)) || (fallible && ret != Rep::Unit) {
            self.ret_out = Some(params[k]);
            k += 1;
        }
        if fallible {
            self.err_out = Some(params[k]);
        }
        let (body, bi) = f.get(":body").map(|(b, i)| (b.clone(), i)).ok_or("no body")?;
        let v = self.expr(&body, &[bi])?;
        if !self.diverged {
            let rt = self.abi.ret.clone();
            if let Some(out) = self.ret_out {
                self.store_v(v, &rt, out, 0)?;
            }
            if fallible {
                let z = self.iconst(types::I32, 0);
                self.b.ins().return_(&[z]);
            } else if let (Rep::S(ty), None) = (ret, self.ret_out) {
                let x = self.scalar(v, ty);
                self.b.ins().return_(&[x]);
            } else {
                self.b.ins().return_(&[]);
            }
        } else {
            self.b.ins().trap(TrapCode::unwrap_user(2));
        }
        self.b.seal_all_blocks();
        Ok(())
    }

    /// Raise an error of type t with payload v: jump to the handler or return the tag.
    fn throw(&mut self, t: &Tree, v: V) -> Res<()> {
        let found = self.handlers.iter().rev().find_map(|h| h.catches.iter().find(|c| same_ty(&c.0, t)).map(|c| (c.1, c.2, h.regions)));
        if let Some((blk, slot, depth)) = found {
            self.store_v(v, t, slot, 0)?;
            self.free_regions(depth)?;
            self.jump(blk);
        } else {
            let k = self.abi.errs.iter().position(|e| same_ty(e, t)).ok_or_else(|| format!("internal: error {} is not declared", show(t, None, false)))?;
            if let Some(out) = self.err_out {
                self.store_v(v, t, out, 0)?;
            }
            self.free_regions(0)?;
            let tag = self.iconst(types::I32, k as i64 + 1);
            self.b.ins().return_(&[tag]);
        }
        self.dead();
        Ok(())
    }

    // ---- expressions ----
    fn expr(&mut self, e: &Tree, p: &[usize]) -> Res<V> {
        match e {
            Tree::Int(i) => {
                return match self.rep(&self.ty_at(p)?)? {
                    Rep::S(ty) => Ok(V::S(self.iconst(ty, *i as i64))),
                    _ => Err("integer literal of a non-integer type".to_string()),
                }
            }
            Tree::Float(x) => {
                return Ok(V::S(if self.ty_at(p)?.is("f32") { self.b.ins().f32const(*x as f32) } else { self.b.ins().f64const(*x) }));
            }
            Tree::Str(text) => {
                let id = self.g.m.declare_anonymous_data(false, false).map_err(|e| e.to_string())?;
                let mut dd = DataDescription::new();
                let bytes: Vec<u8> = if text.is_empty() { vec![0] } else { text.as_bytes().to_vec() };
                dd.define(bytes.into_boxed_slice());
                self.g.m.define_data(id, &dd).map_err(|e| e.to_string())?;
                self.g.strings += 1;
                let gv = self.g.m.declare_data_in_func(id, self.b.func);
                let ptr = self.b.ins().symbol_value(PTR, gv);
                let len = self.iconst(types::I64, text.len() as i64);
                let fat = self.slot(16, 8);
                let f = self.flags();
                self.b.ins().store(f, ptr, fat, 0);
                self.b.ins().store(f, len, fat, 8);
                return Ok(V::M(fat));
            }
            Tree::Sym(n) => {
                if &**n == "true" || &**n == "false" {
                    return Ok(V::S(self.iconst(types::I8, (&**n == "true") as i64)));
                }
                return match self.lookup(n) {
                    Some(Slot::Unit) => Ok(V::Unit),
                    Some(Slot::S(var, _)) => Ok(V::S(self.b.use_var(var))),
                    Some(Slot::M(a)) => Ok(V::M(a)),
                    None => match self.ck.fvals.get(p).cloned() {
                        Some(c) => self.fn_val(&c),
                        None => Err(format!("{} is not a compiled value", n)),
                    },
                };
            }
            Tree::Ref(_) => {
                if let Some(c) = self.ck.fvals.get(p).cloned() {
                    return self.fn_val(&c);
                }
                return match self.ck.calls.get(p).cloned() {
                    Some(c) => self.construct(&c, &[], p),
                    None => Err("a constructor that takes values cannot be used as a value yet".to_string()),
                }
            }
            Tree::List(v) if v.is_empty() => return Ok(V::Unit),
            _ => {}
        }
        let h = e.head().unwrap_or("");
        let c = |i: usize| pj(p, &[i]);
        match h {
            "hole" => Err("a hole cannot be compiled".to_string()),
            "let" => {
                let mark = self.env.len();
                for (i, b) in e.at(1).items().iter().enumerate() {
                    let v = self.expr(b.at(1), &pj(p, &[1, i, 1]))?;
                    let t = self.ty_at(&pj(p, &[1, i, 1]))?;
                    self.bind(b.at(0).s().unwrap_or(""), v, &t)?;
                }
                let v = self.expr(e.at(2), &c(2))?;
                self.env.truncate(mark);
                Ok(v)
            }
            // both branches one after the other: neither sees what the other changes (check), so this is one of the
            // ways they may run
            "par" => {
                self.expr(e.at(1), &c(1))?;
                self.expr(e.at(2), &c(2))?;
                Ok(V::Unit)
            }
            "do" => {
                let mut v = V::Unit;
                for i in 1..e.len() {
                    v = self.expr(e.at(i), &c(i))?;
                }
                Ok(v)
            }
            "if" => {
                let cv = self.expr(e.at(1), &c(1))?;
                let cond = self.scalar(cv, types::I8);
                let t = self.ty_at(p)?;
                let (yes, no, done) = (self.new_block(), self.new_block(), self.new_block());
                let out = self.merge_slot(&t)?;
                self.branch(cond, yes, no);
                for (blk, i) in [(yes, 2), (no, 3)] {
                    self.goto(blk);
                    let v = self.expr(e.at(i), &c(i))?;
                    if !self.diverged {
                        self.merge_set(&out, v, &t)?;
                        self.jump(done);
                    } else {
                        self.b.ins().trap(TrapCode::unwrap_user(2));
                    }
                }
                self.goto(done);
                self.merge_get(&out)
            }
            "the" => self.expr(e.at(2), &c(2)),
            "cast" | "cast%" => self.cast(e, p, h == "cast"),
            "loop" => self.f_loop(e, p),
            "recur" => {
                let lp = self.loops.last().ok_or("recur outside a loop")?;
                let (header, vars) = (lp.header, lp.vars.clone());
                let mut vals = vec![];
                for (i, (_, t)) in vars.iter().enumerate() {
                    let v = self.expr(e.at(i + 1), &c(i + 1))?;
                    vals.push(self.owned(v, t)?);
                }
                for ((slot, t), v) in vars.iter().zip(vals) {
                    match slot {
                        Slot::Unit => {}
                        Slot::S(var, ty) => {
                            let x = self.scalar(v, *ty);
                            self.b.def_var(*var, x);
                        }
                        Slot::M(a) => self.store_v(v, t, *a, 0)?,
                    }
                }
                self.jump(header);
                self.dead();
                Ok(V::Unit)
            }
            "region" => {
                if e.len() == 5 {
                    return Err("(region r :buf ...) is not supported by the compiler yet".to_string());
                }
                let h = self.rt_call("ki_region_new", &[], Some(PTR), &[])?.unwrap();
                self.regions.push((e.at(1).s().unwrap_or("").to_string(), h));
                self.active.push(h);
                let v = self.expr(e.at(2), &c(2))?;
                let t = self.ty_at(p)?;
                let v = if self.diverged { v } else { self.owned(v, &t)? }; // the view may point into the arena
                self.active.pop();
                self.regions.pop();
                if !self.diverged {
                    self.rt_call("ki_region_free", &[PTR], None, &[h])?;
                }
                Ok(v)
            }
            "device" => {
                // the registers are at the address: u is that address
                let av = self.expr(e.at(2).at(2), &pj(p, &[2, 2]))?;
                let ut = self.ck.vartys.get(&pj(p, &[2, 0])).map(|t| subst(t, &self.sub)).ok_or("internal: device type")?;
                let mark = self.env.len();
                self.bind(e.at(2).at(0).s().unwrap_or(""), av, &ut)?;
                let v = self.expr(e.at(3), &c(3))?;
                self.env.truncate(mark);
                Ok(v)
            }
            "map-file" => {
                let mut v = vec![];
                for i in 2..5 {
                    let x = self.expr(e.at(i), &c(i))?;
                    v.push(self.scalar(x, types::I64));
                }
                let ptr = self.rt_call("ki_map_file", &[types::I64, types::I64, types::I64], Some(PTR), &v)?.unwrap();
                let none = self.b.ins().icmp_imm_u(IntCC::Equal, ptr, 0);
                let zero = self.iconst(types::I64, 0);
                let len = self.b.ins().select(none, zero, v[2]);
                let fat = self.slot(16, 8);
                let f = self.flags();
                self.b.ins().store(f, ptr, fat, 0);
                self.b.ins().store(f, len, fat, 8);
                Ok(V::M(fat))
            }
            "arr-of" => {
                // the elements, little-endian, each as large as its type, in data of the program; the value is {ptr, len}
                let t = self.ty_at(p)?;
                let et = t.at(2).at(1).clone();
                let name = et.s().unwrap_or("").to_string();
                let size: usize = match name.as_str() {
                    "u8" | "i8" | "bool" => 1,
                    "u16" | "i16" => 2,
                    "u32" | "i32" | "f32" => 4,
                    _ => 8,
                };
                let mut bytes: Vec<u8> = Vec::new();
                for x in &e.items()[2..] {
                    let bits: u64 = match (x, name.as_str()) {
                        (Tree::Float(f), "f32") => (*f as f32).to_bits() as u64,
                        (Tree::Float(f), _) => f.to_bits(),
                        (Tree::Int(i), "f32") => (*i as f32).to_bits() as u64,
                        (Tree::Int(i), "f64") => (*i as f64).to_bits(),
                        (Tree::Int(i), _) => *i as i64 as u64,
                        (b, _) => b.is("true") as u64,
                    };
                    bytes.extend_from_slice(&bits.to_le_bytes()[..size]);
                }
                let n = (e.len() - 2) as i64;
                if bytes.is_empty() {
                    bytes.push(0);
                }
                let id = self.g.m.declare_anonymous_data(false, false).map_err(|e| e.to_string())?;
                let mut dd = DataDescription::new();
                dd.define(bytes.into_boxed_slice());
                dd.set_align(8);
                self.g.m.define_data(id, &dd).map_err(|e| e.to_string())?;
                let gv = self.g.m.declare_data_in_func(id, self.b.func);
                let ptr = self.b.ins().symbol_value(PTR, gv);
                let len = self.iconst(types::I64, n);
                let fat = self.slot(16, 8);
                let f = self.flags();
                self.b.ins().store(f, ptr, fat, 0);
                self.b.ins().store(f, len, fat, 8);
                Ok(V::M(fat))
            }
            "new-arr" => {
                let nv = self.expr(e.at(2), &c(2))?;
                let n = self.scalar(nv, types::I64);
                let v = self.expr(e.at(3), &c(3))?;
                let t = self.ty_at(&c(3))?;
                let (size, align) = self.tys().size_align(&t)?;
                // a byte count that does not fit u64 becomes a request no allocator can satisfy
                let bytes = self.b.ins().imul_imm_s(n, size as i64);
                let hi = { let k = self.iconst(types::I64, size as i64); self.b.ins().umulhi(n, k) };
                let huge = self.iconst(types::I64, -1);
                let bytes = self.b.ins().select(hi, huge, bytes);
                let h = self.region(e.at(1));
                let al = self.iconst(types::I64, align as i64);
                let ptr = self.rt_call("ki_region_alloc", &[PTR, types::I64, types::I64], Some(PTR), &[h, bytes, al])?.unwrap();
                let (fail, ok) = (self.new_block(), self.new_block());
                self.b.ins().brif(ptr, ok, &[], fail, &[]);
                self.b.switch_to_block(fail);
                self.throw(&sym("oom"), V::Unit)?;
                self.b.ins().trap(TrapCode::unwrap_user(2));
                self.goto(ok);
                // fill
                let i = self.b.declare_var(types::I64);
                let zero = self.iconst(types::I64, 0);
                self.b.def_var(i, zero);
                let (head, body, done) = (self.new_block(), self.new_block(), self.new_block());
                self.jump(head);
                self.b.switch_to_block(head);
                let iv = self.b.use_var(i);
                let more = self.b.ins().icmp(IntCC::UnsignedLessThan, iv, n);
                self.branch(more, body, done);
                self.b.switch_to_block(body);
                let off = self.b.ins().imul_imm_s(iv, size as i64);
                let addr = self.b.ins().iadd(ptr, off);
                self.store_v(v, &t, addr, 0)?;
                let next = self.b.ins().iadd_imm_s(iv, 1);
                self.b.def_var(i, next);
                self.jump(head);
                self.goto(done);
                let fat = self.slot(16, 8);
                let f = self.flags();
                self.b.ins().store(f, ptr, fat, 0);
                self.b.ins().store(f, n, fat, 8);
                Ok(V::M(fat))
            }
            "set-at" => {
                let av = self.place(e.at(1), &c(1))?;
                let at = self.ty_at(&c(1))?;
                let fat = self.mem(av, &at)?;
                let iv = self.expr(e.at(2), &c(2))?;
                let i = self.scalar(iv, types::I64);
                let v = self.expr(e.at(3), &c(3))?;
                let t = self.ty_at(&c(3))?;
                self.elide = self.safe.contains(p);
                let f = self.flags();
                let len = self.b.ins().load(types::I64, f, fat, 8);
                let bad = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, i, len);
                self.abort_if(bad, A_BOUNDS)?;
                let size = self.tys().size_align(&t)?.0;
                let base = self.b.ins().load(PTR, f, fat, 0);
                let off = self.b.ins().imul_imm_s(i, size as i64);
                let addr = self.b.ins().iadd(base, off);
                self.store_v(v, &t, addr, 0)?;
                Ok(V::Unit)
            }
            "new" => {
                let v = self.expr(e.at(2), &c(2))?;
                let t = self.ty_at(&c(2))?;
                let (size, align) = self.tys().size_align(&t)?;
                let h = self.region(e.at(1));
                let (sz, al) = (self.iconst(types::I64, size.max(1) as i64), self.iconst(types::I64, align as i64));
                let ptr = self.rt_call("ki_region_alloc", &[PTR, types::I64, types::I64], Some(PTR), &[h, sz, al])?.unwrap();
                let (fail, ok) = (self.new_block(), self.new_block());
                self.b.ins().brif(ptr, ok, &[], fail, &[]);
                self.b.switch_to_block(fail);
                self.throw(&sym("oom"), V::Unit)?;
                self.b.ins().trap(TrapCode::unwrap_user(2));
                self.goto(ok);
                self.store_v(v, &t, ptr, 0)?;
                Ok(V::S(ptr))
            }
            "box" => {
                let v = self.expr(e.at(1), &c(1))?;
                let t = self.ty_at(&c(1))?;
                let (size, align) = self.tys().size_align(&t)?;
                let (sz, al) = (self.iconst(types::I64, size.max(1) as i64), self.iconst(types::I64, align as i64));
                let ptr = self.rt_call("ki_alloc", &[types::I64, types::I64], Some(PTR), &[sz, al])?.unwrap();
                self.store_v(v, &t, ptr, 0)?;
                Ok(V::S(ptr))
            }
            "unbox" => {
                let pv = self.expr(e.at(1), &c(1))?;
                let ptr = self.scalar(pv, PTR);
                let t = self.ty_at(p)?;
                let (size, align) = self.tys().size_align(&t)?;
                let view = self.load_v(&t, ptr, 0)?;
                let v = self.owned(view, &t)?;
                let (sz, al) = (self.iconst(types::I64, size.max(1) as i64), self.iconst(types::I64, align as i64));
                self.rt_call("ki_free", &[PTR, types::I64, types::I64], None, &[ptr, sz, al])?;
                Ok(v)
            }
            "slice" | "slice-as" => {
                // {ptr + off * size, n}, once the part is known to be within the array (slice-as: off in bytes, n * size of T)
                let k = (h == "slice-as") as usize;
                let ov = self.expr(e.at(2 + k), &c(2 + k))?;
                let o = self.scalar(ov, types::I64);
                let nv = self.expr(e.at(3 + k), &c(3 + k))?;
                let n = self.scalar(nv, types::I64);
                let name = e.at(1 + k).s().unwrap_or("");
                let slot = self.lookup(name).ok_or("unknown variable")?;
                let fat = match slot {
                    Slot::M(a) => a,
                    _ => return Err("internal: slice of an array not in memory".to_string()),
                };
                let bt = self.ck.vartys.get(&c(4 + k)).map(|t| subst(t, &self.sub)).ok_or("internal: slice type")?;
                let size = self.tys().size_align(bt.at(2).at(1))?.0;
                let f = self.flags();
                let len = self.b.ins().load(types::I64, f, fat, 8);
                self.elide = self.safe.contains(p);
                let bad = if k == 0 {
                    let big = self.b.ins().icmp(IntCC::UnsignedGreaterThan, n, len);
                    let rest = self.b.ins().isub(len, n);
                    let far = self.b.ins().icmp(IntCC::UnsignedGreaterThan, o, rest);
                    self.b.ins().bor(big, far)
                } else {
                    let far = self.b.ins().icmp(IntCC::UnsignedGreaterThan, o, len);
                    let rest = self.b.ins().isub(len, o);
                    let room = self.b.ins().udiv_imm_u(rest, size as i64);
                    let big = self.b.ins().icmp(IntCC::UnsignedGreaterThan, n, room);
                    self.b.ins().bor(big, far)
                };
                self.abort_if(bad, A_BOUNDS)?;
                self.elide = false;
                let base = self.b.ins().load(PTR, f, fat, 0);
                let off = self.b.ins().imul_imm_s(o, if k == 0 { size as i64 } else { 1 });
                let ptr = self.b.ins().iadd(base, off);
                let s2 = self.slot(16, 8);
                self.b.ins().store(f, ptr, s2, 0);
                self.b.ins().store(f, n, s2, 8);
                let mark = self.env.len();
                self.env.push((e.at(4 + k).s().unwrap_or("").to_string(), Slot::M(s2), bt.clone()));
                let v = self.expr(e.at(5 + k), &c(5 + k))?;
                self.env.truncate(mark);
                Ok(v)
            }
            "borrow" | "borrow!" => {
                let name = e.at(1).s().unwrap_or("");
                let slot = self.lookup(name).ok_or("unknown variable")?;
                let boxed = self.env.iter().rev().find(|x| x.0 == name).map_or(false, |x| x.2.head() == Some("own"));
                let bt = self.ck.vartys.get(&c(2)).map(|t| subst(t, &self.sub)).ok_or("internal: borrow type")?;
                let inner = bt.at(2).clone();
                if self.env.iter().rev().find(|x| x.0 == name).map_or(false, |x| x.2.head_in(&["&", "&!"])) {
                    // reborrow: the same pointer under a new name
                    let mark = self.env.len();
                    self.env.push((e.at(2).s().unwrap_or("").to_string(), slot, bt.clone()));
                    let v = self.expr(e.at(3), &c(3))?;
                    self.env.truncate(mark);
                    return Ok(v);
                }
                let mut spill = None;
                let ptr = match &slot {
                    Slot::M(a) => {
                        if unsized_ty(&inner) {
                            return Err("borrowing an unsized value".to_string());
                        }
                        // a variable holding a fat borrow is itself an aggregate: its slot is the place
                        *a
                    }
                    Slot::S(var, ty) => {
                        let x = self.b.use_var(*var);
                        if !boxed {
                            let a = self.slot(ty.bytes(), ty.bytes());
                            let f = self.flags();
                            self.b.ins().store(f, x, a, 0);
                            spill = Some((a, *var, *ty));
                            a
                        } else {
                            x // (own T): the box pointer is the borrow
                        }
                    }
                    Slot::Unit => self.slot(1, 1),
                };
                let mark = self.env.len();
                let var = self.b.declare_var(PTR);
                self.b.def_var(var, ptr);
                self.env.push((e.at(2).s().unwrap_or("").to_string(), Slot::S(var, PTR), bt.clone()));
                let v = self.expr(e.at(3), &c(3))?;
                self.env.truncate(mark);
                if let (Some((a, var, ty)), true) = (spill, h == "borrow!") {
                    let f = self.flags();
                    let x = self.b.ins().load(ty, f, a, 0);
                    self.b.def_var(var, x);
                }
                Ok(v)
            }
            "deref" => {
                let pv = self.place(e.at(1), &c(1))?;
                let ptr = self.scalar(pv, PTR);
                let t = self.ty_at(p)?;
                self.load_v(&t, ptr, 0)
            }
            "grow!" => {
                // (grow! (. c f) n x): the array in the field gets n elements, the new ones x
                let pv = self.place(e.at(1), &c(1))?;
                let fat = match pv {
                    V::M(a) => a,
                    pv => self.scalar(pv, PTR),
                };
                let nv = self.expr(e.at(2), &c(2))?;
                let n = self.scalar(nv, types::I64);
                let v = self.expr(e.at(3), &c(3))?;
                let t = self.ty_at(&c(3))?;
                let (size, align) = self.tys().size_align(&t)?;
                let at = self.ty_at(&c(1))?;
                let h = self.region(at.at(1));
                let f = self.flags();
                let old_ptr = self.b.ins().load(PTR, f, fat, 0);
                let old_len = self.b.ins().load(types::I64, f, fat, 8);
                let (grow, done) = (self.new_block(), self.new_block());
                let more = self.b.ins().icmp(IntCC::UnsignedGreaterThan, n, old_len);
                self.branch(more, grow, done);
                self.b.switch_to_block(grow);
                let bytes = self.b.ins().imul_imm_s(n, size as i64);
                let hi = { let k = self.iconst(types::I64, size as i64); self.b.ins().umulhi(n, k) };
                let huge = self.iconst(types::I64, -1);
                let bytes = self.b.ins().select(hi, huge, bytes);
                let old_bytes = self.b.ins().imul_imm_s(old_len, size as i64);
                let al = self.iconst(types::I64, align as i64);
                let ptr = self.rt_call("ki_region_grow", &[PTR, PTR, types::I64, types::I64, types::I64], Some(PTR), &[h, old_ptr, old_bytes, bytes, al])?.unwrap();
                let (fail, ok) = (self.new_block(), self.new_block());
                self.b.ins().brif(ptr, ok, &[], fail, &[]);
                self.b.switch_to_block(fail);
                self.throw(&sym("oom"), V::Unit)?;
                self.b.ins().trap(TrapCode::unwrap_user(2));
                self.goto(ok);
                let i = self.b.declare_var(types::I64);
                self.b.def_var(i, old_len);
                let (head, body, filled) = (self.new_block(), self.new_block(), self.new_block());
                self.jump(head);
                self.b.switch_to_block(head);
                let iv = self.b.use_var(i);
                let lt = self.b.ins().icmp(IntCC::UnsignedLessThan, iv, n);
                self.branch(lt, body, filled);
                self.b.switch_to_block(body);
                let off = self.b.ins().imul_imm_s(iv, size as i64);
                let addr = self.b.ins().iadd(ptr, off);
                self.store_v(v, &t, addr, 0)?;
                let next = self.b.ins().iadd_imm_s(iv, 1);
                self.b.def_var(i, next);
                self.jump(head);
                self.goto(filled);
                self.b.ins().store(f, ptr, fat, 0);
                self.b.ins().store(f, n, fat, 8);
                self.jump(done);
                self.goto(done);
                Ok(V::Unit)
            }
            "set!" => {
                let pv = self.place(e.at(1), &c(1))?;
                // a field that is an array is the place of its pair (pointer, length): a new array goes there
                let ptr = match pv {
                    V::M(a) => a,
                    pv => self.scalar(pv, PTR),
                };
                let v = self.expr(e.at(2), &c(2))?;
                let t = self.ty_at(&c(2))?;
                self.store_v(v, &t, ptr, 0)?;
                Ok(V::Unit)
            }
            "." => {
                let pv = self.place(e.at(1), &c(1))?;
                let ptr = self.scalar(pv, PTR);
                let bt = self.ty_at(&c(1))?;
                let (hh, args) = user(bt.at(2)).ok_or("field access on a non-struct")?;
                let d = decl_of(&self.s.store, &hh).ok_or("not a type")?;
                let idx = d.items.iter().position(|x| Some(&x.0[..]) == e.at(2).s()).ok_or("no such field")?;
                let (off, ft) = self.tys().fields_of(&hh, &args, None)?.0[idx].clone();
                let addr = if off == 0 { ptr } else { self.b.ins().iadd_imm_s(ptr, off as i64) };
                // a field that is an array: the borrow of the array is the pair that lies in the field
                Ok(if ft.head() == Some("arr") { V::M(addr) } else { V::S(addr) })
            }
            "dot" => {
                let mut ptrs = vec![];
                let mut lens = vec![];
                for i in 1..3 {
                    let av = self.place(e.at(i), &c(i))?;
                    let at = self.ty_at(&c(i))?;
                    let fat = self.mem(av, &at)?;
                    let f = self.flags();
                    lens.push(self.b.ins().load(types::I64, f, fat, 8));
                    ptrs.push(self.b.ins().load(PTR, f, fat, 0));
                }
                self.elide = self.safe.contains(p);
                let bad = self.b.ins().icmp(IntCC::NotEqual, lens[0], lens[1]);
                self.abort_if(bad, A_BOUNDS)?;
                let r = self.rt_call("ki_dot", &[PTR, PTR, types::I64], Some(types::F32), &[ptrs[0], ptrs[1], lens[0]])?.unwrap();
                Ok(V::S(r))
            }
            "get" | "len" => {
                let av = self.place(e.at(1), &c(1))?;
                let at = self.ty_at(&c(1))?;
                let fat = self.mem(av, &at)?;
                let f = self.flags();
                let len = self.b.ins().load(types::I64, f, fat, 8);
                if h == "len" {
                    return Ok(V::S(len));
                }
                let iv = self.expr(e.at(2), &c(2))?;
                self.elide = self.safe.contains(p);
                let i = self.scalar(iv, types::I64);
                let bad = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, i, len);
                self.abort_if(bad, A_BOUNDS)?;
                let t = self.ty_at(p)?;
                let size = self.tys().size_align(&t)?.0;
                let base = self.b.ins().load(PTR, f, fat, 0);
                let off = self.b.ins().imul_imm_s(i, size as i64);
                let addr = self.b.ins().iadd(base, off);
                self.load_v(&t, addr, 0)
            }
            "raise" => {
                let v = self.expr(e.at(1), &c(1))?;
                let t = self.ty_at(&c(1))?;
                self.throw(&t, v)?;
                Ok(V::Unit)
            }
            "try" => self.f_try(e, p),
            "match" => self.f_match(e, p),
            "assert" | "admit" | "unfold" | "use" | "intro" | "inst" | "witness" => Ok(V::Unit),
            "obtain" => self.expr(e.at(3), &c(3)),
            "forall" | "exists" => Err("quantifiers exist only in specifications".to_string()),
            "rgn" => Err("a function with its regions named, (rgn f r...), cannot be used as a value yet".to_string()),
            _ if crate::schema::op_arity(h).is_some() => self.op(h, e, p),
            _ => self.call(e, p),
        }
    }

    /// Operand read in place (no copy).
    fn place(&mut self, e: &Tree, p: &[usize]) -> Res<V> {
        self.expr(e, p)
    }

    // merge points: a Cranelift variable for scalars, a stack slot for aggregates
    fn merge_slot(&mut self, t: &Tree) -> Res<Slot> {
        Ok(match self.rep(t)? {
            Rep::Unit => Slot::Unit,
            Rep::S(ty) => {
                let var = self.b.declare_var(ty);
                let z = self.scalar(V::Unit, ty);
                self.b.def_var(var, z);
                Slot::S(var, ty)
            }
            Rep::M(s, a) => Slot::M(self.slot(s, a)),
        })
    }
    fn merge_set(&mut self, out: &Slot, v: V, t: &Tree) -> Res<()> {
        match out {
            Slot::Unit => {}
            Slot::S(var, ty) => {
                let x = self.scalar(v, *ty);
                self.b.def_var(*var, x);
            }
            Slot::M(a) => self.store_v(v, t, *a, 0)?,
        }
        Ok(())
    }
    fn merge_get(&mut self, out: &Slot) -> Res<V> {
        Ok(match out {
            Slot::Unit => V::Unit,
            Slot::S(var, _) => V::S(self.b.use_var(*var)),
            Slot::M(a) => V::M(*a),
        })
    }

    fn f_loop(&mut self, e: &Tree, p: &[usize]) -> Res<V> {
        let mark = self.env.len();
        let mut inits = vec![];
        for (i, b) in e.at(1).items().iter().enumerate() {
            let v = self.expr(b.at(1), &pj(p, &[1, i, 1]))?;
            inits.push((b.at(0).s().unwrap_or("").to_string(), v, self.ty_at(&pj(p, &[1, i, 1]))?));
        }
        let mut vars = vec![];
        for (name, v, t) in inits {
            self.bind(&name, v, &t)?;
            vars.push((self.env.last().unwrap().1.clone(), t));
        }
        let header = self.new_block();
        self.jump(header);
        self.goto(header);
        self.loops.push(LoopCx { header, vars });
        let n = e.len();
        let v = self.expr(e.at(n - 1), &pj(p, &[n - 1]))?;
        self.loops.pop();
        self.env.truncate(mark);
        Ok(v)
    }

    fn f_try(&mut self, e: &Tree, p: &[usize]) -> Res<V> {
        let t = self.ty_at(p)?;
        let out = self.merge_slot(&t)?;
        let done = self.new_block();
        let mut catches = vec![];
        for (i, c) in e.items().iter().enumerate().skip(2) {
            let et = self.ck.vartys.get(&pj(p, &[i, 1, 0])).map(|x| subst(x, &self.sub)).ok_or("internal: catch type")?;
            let (s, a) = self.tys().size_align(&et)?;
            let slot = self.slot(s.max(1), a);
            catches.push((et, self.new_block(), slot, c.clone(), i));
        }
        self.handlers.push(Handler { catches: catches.iter().map(|c| (c.0.clone(), c.1, c.2)).collect(), regions: self.active.len() });
        let v = self.expr(e.at(1), &pj(p, &[1]))?;
        self.handlers.pop();
        if !self.diverged {
            self.merge_set(&out, v, &t)?;
            self.jump(done);
        } else {
            self.b.ins().trap(TrapCode::unwrap_user(2));
        }
        for (et, blk, slot, c, i) in catches {
            self.goto(blk);
            let mark = self.env.len();
            let payload = self.load_v(&et, slot, 0)?;
            self.bind(c.at(1).at(0).s().unwrap_or(""), payload, &et)?;
            let v = self.expr(c.at(2), &pj(p, &[i, 2]))?;
            self.env.truncate(mark);
            if !self.diverged {
                self.merge_set(&out, v, &t)?;
                self.jump(done);
            } else {
                self.b.ins().trap(TrapCode::unwrap_user(2));
            }
        }
        self.goto(done);
        self.merge_get(&out)
    }

    fn f_match(&mut self, e: &Tree, p: &[usize]) -> Res<V> {
        let sv = self.expr(e.at(1), &pj(p, &[1]))?;
        let st = self.ty_at(&pj(p, &[1]))?;
        let sv = self.owned(sv, &st)?;
        let t = self.ty_at(p)?;
        let out = self.merge_slot(&t)?;
        let done = self.new_block();
        for (i, arm) in e.items().iter().enumerate().skip(2) {
            let next = self.new_block();
            let mark = self.env.len();
            self.pattern(arm.at(0), &pj(p, &[i, 0]), sv, &st, next)?;
            let v = self.expr(arm.at(1), &pj(p, &[i, 1]))?;
            self.env.truncate(mark);
            if !self.diverged {
                self.merge_set(&out, v, &t)?;
                self.jump(done);
            } else {
                self.b.ins().trap(TrapCode::unwrap_user(2));
            }
            self.goto(next);
        }
        self.abort(A_MATCH)?;
        self.goto(done);
        self.merge_get(&out)
    }

    /// Test a pattern against v; jump to fail when it does not match, bind its variables otherwise.
    fn pattern(&mut self, pt: &Tree, p: &[usize], v: V, t: &Tree, fail: Block) -> Res<()> {
        if let Some(n) = pt.s() {
            if n == "_" {
                return Ok(());
            }
            if n == "true" || n == "false" {
                let x = self.scalar(v, types::I8);
                let ok = self.new_block();
                if n == "true" {
                    self.branch(x, ok, fail);
                } else {
                    self.branch(x, fail, ok);
                }
                self.b.switch_to_block(ok);
                return Ok(());
            }
            return self.bind(n, v, t);
        }
        if let Tree::Int(i) = pt {
            let ty = match self.rep(t)? {
                Rep::S(ty) => ty,
                _ => return Err("literal pattern on a non-integer".to_string()),
            };
            let x = self.scalar(v, ty);
            let bad = self.b.ins().icmp_imm_s(IntCC::NotEqual, x, *i as i64);
            let ok = self.new_block();
            self.branch(bad, fail, ok);
            self.b.switch_to_block(ok);
            return Ok(());
        }
        let head = if pt.is_list() { pt.at(0) } else { pt };
        let r = head.rf().ok_or("bad pattern")?;
        let (hh, args) = user(t).ok_or("constructor pattern on a non-user type")?;
        let d = decl_of(&self.s.store, &hh).ok_or("not a type")?;
        let addr = self.mem(v, t)?;
        let fields = if d.kind == "enum" {
            let member = r.member.as_deref().ok_or("enum pattern without a constructor")?;
            let idx = d.items.iter().position(|x| x.0 == member).ok_or("no such constructor")?;
            let f = self.flags();
            let tag = self.b.ins().load(types::I32, f, addr, 0);
            let bad = self.b.ins().icmp_imm_s(IntCC::NotEqual, tag, idx as i64);
            let ok = self.new_block();
            self.branch(bad, fail, ok);
            self.b.switch_to_block(ok);
            let start = self.tys().payload_off(&hh, &args)?;
            self.tys().fields_of(&hh, &args, Some((member, start)))?.0
        } else {
            self.tys().fields_of(&hh, &args, None)?.0
        };
        for (i, (off, ft)) in fields.iter().enumerate() {
            let fv = self.load_v(ft, addr, *off)?;
            self.pattern(pt.at(i + 1), &pj(p, &[i + 1]), fv, ft, fail)?;
        }
        Ok(())
    }

    fn construct(&mut self, c: &CallRec, args: &[(V, Tree)], _p: &[usize]) -> Res<V> {
        let (hh, member) = match &c.target {
            Target::Ctor(h, m) => (h.clone(), m.clone()),
            _ => return Err("internal: not a constructor".to_string()),
        };
        let t = subst(&c.ret, &self.sub);
        let targs = user(&t).map(|x| x.1).unwrap_or_default();
        let (size, align) = self.tys().size_align(&t)?;
        let addr = self.slot(size, align);
        let fields = match &member {
            Some(m) => {
                let d = decl_of(&self.s.store, &hh).ok_or("not a type")?;
                let idx = d.items.iter().position(|x| x.0 == *m).ok_or("no such constructor")?;
                let tag = self.iconst(types::I32, idx as i64);
                let f = self.flags();
                self.b.ins().store(f, tag, addr, 0);
                let start = self.tys().payload_off(&hh, &targs)?;
                self.tys().fields_of(&hh, &targs, Some((m, start)))?.0
            }
            None => self.tys().fields_of(&hh, &targs, None)?.0,
        };
        for ((off, ft), (v, _)) in fields.iter().zip(args.iter()) {
            self.store_v(*v, ft, addr, *off)?;
        }
        Ok(V::M(addr))
    }

    /// May the callee assume its :pre at this call site?
    /// A definition used as a value: the address of the function that stands for it (Gen::fn_value).
    fn fn_val(&mut self, c: &CallRec) -> Res<V> {
        let (h, gens): (String, Vec<Tree>) = match &c.target {
            Target::Def(h) => (h.clone(), c.gens.iter().map(|g| subst(g, &self.sub)).collect()),
            Target::SelfDef => {
                let sig = sig_of(&self.s.store, &self.hash);
                (self.hash.clone(), sig.gen.iter().map(|g| subst(&sym(&g.0), &self.sub)).collect())
            }
            _ => return Err("this is not a function that can be used as a value".to_string()),
        };
        let id = self.g.fn_value(self.s, &h, &gens)?;
        let fr = self.g.m.declare_func_in_func(id, self.b.func);
        Ok(V::S(self.b.ins().func_addr(PTR, fr)))
    }

    fn callee_trust(&self, h: &str, p: &[usize]) -> bool {
        !has_pre(self.s, h) || (self.trust && self.safe.contains(p))
    }

    fn call(&mut self, e: &Tree, p: &[usize]) -> Res<V> {
        let c = self.ck.calls.get(p).cloned().ok_or("internal: unresolved call")?;
        // a call through a value: the value first, then the arguments
        let ind = if c.target == Target::Value {
            let f = self.expr(e.at(0), &pj(p, &[0]))?;
            Some(self.scalar(f, PTR))
        } else {
            None
        };
        let mut args = vec![];
        for i in 1..e.len() {
            let v = self.expr(e.at(i), &pj(p, &[i]))?;
            args.push((v, subst(&c.params[i - 1], &self.sub)));
        }
        let fid = match &c.target {
            Target::Ctor(..) => return self.construct(&c, &args, p),
            Target::Value => None,
            Target::SelfDef => Some({
                if self.callee_trust(&self.hash, p) == self.trust {
                    self.id
                } else {
                    let sig = sig_of(&self.s.store, &self.hash);
                    let gens: Vec<Tree> = sig.gen.iter().map(|g| subst(&sym(&g.0), &self.sub)).collect();
                    let h = self.hash.clone();
                    self.g.instance(self.s, &h, &gens, None, false)?
                }
            }),
            Target::Def(h) => {
                let gens: Vec<Tree> = c.gens.iter().map(|g| subst(g, &self.sub)).collect();
                let trust = self.callee_trust(h, p);
                Some(self.g.instance(self.s, h, &gens, None, trust)?)
            }
        };
        let ret_t = subst(&c.ret, &self.sub);
        let mut errs = err_types(&c.effs, &self.sub);
        if ind.is_some() {
            // the order a function value gives its errors in (Gen::fn_value)
            errs.sort_by_key(|x| show(x, None, true));
        }
        let ret = self.rep(&ret_t)?;
        let fallible = !errs.is_empty();
        let mut cl = vec![];
        for r in &c.rgns {
            cl.push(self.region(r));
        }
        for (v, t) in &args {
            match self.rep(t)? {
                Rep::Unit => {}
                Rep::S(ty) => cl.push(self.scalar(*v, ty)),
                Rep::M(..) => cl.push(self.mem(*v, t)?),
            }
        }
        let mut ret_slot = None;
        if matches!(ret, Rep::M(..)) || (fallible && ret != Rep::Unit) {
            let (s, a) = self.tys().size_align(&ret_t)?;
            let x = self.slot(s, a);
            ret_slot = Some(x);
            cl.push(x);
        }
        let mut err_slot = None;
        if fallible {
            let mut size = 8;
            for et in &errs {
                size = size.max(self.tys().size_align(et)?.0);
            }
            let x = self.slot(size, 8);
            err_slot = Some(x);
            cl.push(x);
        }
        let call = match (fid, ind) {
            (Some(fid), _) => {
                let fr = self.g.m.declare_func_in_func(fid, self.b.func);
                self.b.ins().call(fr, &cl)
            }
            (None, Some(fp)) => {
                let abi = Abi { rgns: 0, params: args.iter().map(|a| a.1.clone()).collect(), ret: ret_t.clone(), errs: errs.clone() };
                let sig = self.g.signature(&Tys(&self.s.store), &abi)?;
                let sr = self.b.import_signature(sig);
                self.b.ins().call_indirect(sr, fp, &cl)
            }
            (None, None) => return Err("internal: no callee".to_string()),
        };
        let res = self.b.inst_results(call).first().copied();
        if fallible {
            let tag = res.ok_or("internal: no tag")?;
            let ok = self.new_block();
            let mut next = self.new_block();
            self.b.ins().brif(tag, next, &[], ok, &[]);
            for (k, et) in errs.iter().enumerate() {
                self.b.switch_to_block(next);
                let this = self.new_block();
                next = self.new_block();
                let is = self.b.ins().icmp_imm_s(IntCC::Equal, tag, k as i64 + 1);
                self.branch(is, this, next);
                self.b.switch_to_block(this);
                let payload = self.load_v(et, err_slot.unwrap(), 0)?;
                self.throw(et, payload)?;
                self.b.ins().trap(TrapCode::unwrap_user(2));
            }
            self.b.switch_to_block(next);
            self.b.ins().trap(TrapCode::unwrap_user(2));
            self.goto(ok);
        }
        Ok(match (ret, ret_slot) {
            (Rep::Unit, _) => V::Unit,
            (_, Some(slot)) => self.load_v(&ret_t, slot, 0)?,
            (Rep::S(_), None) => V::S(res.ok_or("internal: no result")?),
            (Rep::M(..), None) => return Err("internal: aggregate result without a slot".to_string()),
        })
    }

    fn cast(&mut self, e: &Tree, p: &[usize], checked: bool) -> Res<V> {
        let v = self.expr(e.at(2), &pj(p, &[2]))?;
        self.elide = self.safe.contains(p);
        let (from, to) = (self.ty_at(&pj(p, &[2]))?, self.ty_at(p)?);
        let (ft, fs) = prim(from.s().unwrap_or("")).ok_or("cast from a non-number")?;
        let (tt, ts) = prim(to.s().unwrap_or("")).ok_or("cast to a non-number")?;
        let x = self.scalar(v, ft);
        let (ff, tf) = (ft.is_float(), tt.is_float());
        let r = if ff && tf {
            if tt.bits() > ft.bits() {
                self.b.ins().fpromote(tt, x)
            } else if tt.bits() < ft.bits() {
                self.b.ins().fdemote(tt, x)
            } else {
                x
            }
        } else if ff {
            if ts { self.b.ins().fcvt_to_sint_sat(tt, x) } else { self.b.ins().fcvt_to_uint_sat(tt, x) }
        } else if tf {
            if fs { self.b.ins().fcvt_from_sint(tt, x) } else { self.b.ins().fcvt_from_uint(tt, x) }
        } else {
            let (fb, tb) = (ft.bits(), tt.bits());
            let fits = (fs == ts && tb >= fb) || (ts && !fs && tb > fb);
            if checked && !fits {
                let wide = if fb == 64 { x } else if fs { self.b.ins().sextend(types::I64, x) } else { self.b.ins().uextend(types::I64, x) };
                let hi: i64 = if ts { ((1i128 << (tb - 1)) - 1) as i64 } else if tb == 64 { i64::MAX } else { ((1i128 << tb) - 1) as i64 };
                let bad = if fs {
                    let lo: i64 = if ts { -(1i128 << (tb - 1)) as i64 } else { 0 };
                    let a = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, wide, lo);
                    let b2 = if !ts && tb == 64 { self.iconst(types::I8, 0) } else { self.b.ins().icmp_imm_s(IntCC::SignedGreaterThan, wide, hi) };
                    self.b.ins().bor(a, b2)
                } else {
                    self.b.ins().icmp_imm_s(IntCC::UnsignedGreaterThan, wide, hi)
                };
                self.abort_if(bad, A_CAST)?;
            }
            if tb > fb {
                if fs { self.b.ins().sextend(tt, x) } else { self.b.ins().uextend(tt, x) }
            } else if tb < fb {
                self.b.ins().ireduce(tt, x)
            } else {
                x
            }
        };
        Ok(V::S(r))
    }

    fn op(&mut self, h: &str, e: &Tree, p: &[usize]) -> Res<V> {
        let c = |i: usize| pj(p, &[i]);
        if h == "and" || h == "or" {
            // short-circuit, left to right
            let var = self.b.declare_var(types::I8);
            let done = self.new_block();
            for i in 1..e.len() {
                let v = self.expr(e.at(i), &c(i))?;
                let x = self.scalar(v, types::I8);
                self.b.def_var(var, x);
                let next = self.new_block();
                if h == "and" {
                    self.branch(x, next, done);
                } else {
                    self.branch(x, done, next);
                }
                self.b.switch_to_block(next);
            }
            self.jump(done);
            self.goto(done);
            return Ok(V::S(self.b.use_var(var)));
        }
        if h == "not" {
            let v = self.expr(e.at(1), &c(1))?;
            let x = self.scalar(v, types::I8);
            return Ok(V::S(self.b.ins().icmp_imm_s(IntCC::Equal, x, 0)));
        }
        if h == "mmio-load" || h == "mmio-store" {
            let pv = self.expr(e.at(1), &c(1))?;
            let ptr = self.scalar(pv, PTR);
            if h == "mmio-load" {
                let t = self.ty_at(p)?;
                return self.load_v(&t, ptr, 0);
            }
            let v = self.expr(e.at(2), &c(2))?;
            let t = self.ty_at(&c(2))?;
            self.store_v(v, &t, ptr, 0)?;
            return Ok(V::Unit);
        }
        let t = self.ty_at(&c(1))?;
        let av = self.expr(e.at(1), &c(1))?;
        let bv = self.expr(e.at(2), &c(2))?;
        self.elide = self.safe.contains(p);
        if self.rep(&t)? == Rep::Unit {
            return Ok(V::S(self.iconst(types::I8, (h == "=") as i64)));
        }
        let (ty, signed) = prim(t.s().unwrap_or("")).or_else(|| match self.rep(&t) {
            Ok(Rep::S(ty)) => Some((ty, false)),
            _ => None,
        }).ok_or_else(|| format!("operator {} on values of type {} is not supported yet", h, show(&t, None, false)))?;
        let (a, b) = (self.scalar(av, ty), self.scalar(bv, ty));
        if ty.is_float() {
            let cc = match h {
                "+" => return Ok(V::S(self.b.ins().fadd(a, b))),
                "-" => return Ok(V::S(self.b.ins().fsub(a, b))),
                "*" => return Ok(V::S(self.b.ins().fmul(a, b))),
                "/" => return Ok(V::S(self.b.ins().fdiv(a, b))),
                "<" => FloatCC::LessThan,
                "<=" => FloatCC::LessThanOrEqual,
                ">" => FloatCC::GreaterThan,
                ">=" => FloatCC::GreaterThanOrEqual,
                "=" => FloatCC::Equal,
                _ => FloatCC::NotEqual,
            };
            return Ok(V::S(self.b.ins().fcmp(cc, a, b)));
        }
        let cmp = |s: IntCC, u: IntCC| if signed { s } else { u };
        let cc = match h {
            "<" => Some(cmp(IntCC::SignedLessThan, IntCC::UnsignedLessThan)),
            "<=" => Some(cmp(IntCC::SignedLessThanOrEqual, IntCC::UnsignedLessThanOrEqual)),
            ">" => Some(cmp(IntCC::SignedGreaterThan, IntCC::UnsignedGreaterThan)),
            ">=" => Some(cmp(IntCC::SignedGreaterThanOrEqual, IntCC::UnsignedGreaterThanOrEqual)),
            "=" => Some(IntCC::Equal),
            "!=" => Some(IntCC::NotEqual),
            _ => None,
        };
        if let Some(cc) = cc {
            return Ok(V::S(self.b.ins().icmp(cc, a, b)));
        }
        let bits = ty.bits();
        let r = match h {
            "+%" => self.b.ins().iadd(a, b),
            "-%" => self.b.ins().isub(a, b),
            "*%" => self.b.ins().imul(a, b),
            "bit-and" => self.b.ins().band(a, b),
            "bit-or" => self.b.ins().bor(a, b),
            "bit-xor" => self.b.ins().bxor(a, b),
            "shl" => self.b.ins().ishl(a, b),
            "shr" => if signed { self.b.ins().sshr(a, b) } else { self.b.ins().ushr(a, b) },
            "/" | "mod" => {
                let zero = self.b.ins().icmp_imm_s(IntCC::Equal, b, 0);
                self.abort_if(zero, A_DIV)?;
                if signed {
                    let m1 = self.b.ins().icmp_imm_s(IntCC::Equal, b, -1);
                    let min = self.b.ins().icmp_imm_s(IntCC::Equal, a, (-(1i128 << (bits - 1))) as i64);
                    let bad = self.b.ins().band(m1, min);
                    self.abort_if(bad, A_OVERFLOW)?;
                }
                match (h, signed) {
                    ("/", true) => self.b.ins().sdiv(a, b),
                    ("/", false) => self.b.ins().udiv(a, b),
                    (_, true) => self.b.ins().srem(a, b),
                    _ => self.b.ins().urem(a, b),
                }
            }
            "+" | "-" | "*" if bits < 64 => {
                // widen, compute exactly, check the range, narrow
                let ext = |fx: &mut Self, x: Value| if signed { fx.b.ins().sextend(types::I64, x) } else { fx.b.ins().uextend(types::I64, x) };
                let (wa, wb) = (ext(self, a), ext(self, b));
                let w = match h {
                    "+" => self.b.ins().iadd(wa, wb),
                    "-" => self.b.ins().isub(wa, wb),
                    _ => self.b.ins().imul(wa, wb),
                };
                let (lo, hi): (i64, i64) = if signed { (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1) } else { (0, (1i64 << bits) - 1) };
                let below = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, w, lo);
                let above = self.b.ins().icmp_imm_s(IntCC::SignedGreaterThan, w, hi);
                let bad = self.b.ins().bor(below, above);
                self.abort_if(bad, A_OVERFLOW)?;
                self.b.ins().ireduce(ty, w)
            }
            "+" => {
                let r = self.b.ins().iadd(a, b);
                let bad = if signed {
                    let (x, y) = (self.b.ins().bxor(a, r), self.b.ins().bxor(b, r));
                    let z = self.b.ins().band(x, y);
                    self.b.ins().icmp_imm_s(IntCC::SignedLessThan, z, 0)
                } else {
                    self.b.ins().icmp(IntCC::UnsignedLessThan, r, a)
                };
                self.abort_if(bad, A_OVERFLOW)?;
                r
            }
            "-" => {
                let r = self.b.ins().isub(a, b);
                let bad = if signed {
                    let (x, y) = (self.b.ins().bxor(a, b), self.b.ins().bxor(a, r));
                    let z = self.b.ins().band(x, y);
                    self.b.ins().icmp_imm_s(IntCC::SignedLessThan, z, 0)
                } else {
                    self.b.ins().icmp(IntCC::UnsignedLessThan, a, b)
                };
                self.abort_if(bad, A_OVERFLOW)?;
                r
            }
            "*" => {
                let r = self.b.ins().imul(a, b);
                let bad = if signed {
                    let hi = self.b.ins().smulhi(a, b);
                    let sign = self.b.ins().sshr_imm_s(r, 63);
                    self.b.ins().icmp(IntCC::NotEqual, hi, sign)
                } else {
                    let hi = self.b.ins().umulhi(a, b);
                    self.b.ins().icmp_imm_s(IntCC::NotEqual, hi, 0)
                };
                self.abort_if(bad, A_OVERFLOW)?;
                r
            }
            _ => return Err(format!("operator {} is not supported by the compiler", h)),
        };
        Ok(V::S(r))
    }
}

// ---- run-time support (host side, for the JIT) -----------------------------------

pub mod rt {
    use std::alloc::{alloc, dealloc, Layout};
    use std::io::Read;
    use std::fs::File;
    use std::os::fd::{FromRawFd, IntoRawFd};

    pub struct Region {
        chunks: Vec<(*mut u8, Layout)>,
        cur: *mut u8,
        left: usize,
    }
    const CHUNK: usize = 64 * 1024;

    pub extern "C" fn ki_region_new() -> *mut Region {
        Box::into_raw(Box::new(Region { chunks: vec![], cur: std::ptr::null_mut(), left: 0 }))
    }
    pub extern "C" fn ki_region_alloc(r: *mut Region, size: u64, align: u64) -> *mut u8 {
        if r.is_null() {
            return std::ptr::null_mut();
        }
        let r = unsafe { &mut *r };
        let (size, align) = (size as usize, (align as usize).max(1));
        let pad = (align - (r.cur as usize) % align) % align;
        if r.cur.is_null() || pad + size > r.left {
            let n = (size + align).max(CHUNK);
            let layout = match Layout::from_size_align(n, 16) {
                Ok(l) => l,
                Err(_) => return std::ptr::null_mut(),
            };
            let p = unsafe { alloc(layout) };
            if p.is_null() {
                return p;
            }
            r.chunks.push((p, layout));
            r.cur = p;
            r.left = n;
        }
        let pad = (align - (r.cur as usize) % align) % align;
        let out = unsafe { r.cur.add(pad) };
        r.cur = unsafe { out.add(size) };
        r.left -= pad + size;
        out
    }
    /// The array of old bytes at p, in region r, made new bytes long: in place when it is the last thing allocated in
    /// the chunk and the chunk has room; else in a new place (a chunk with room to grow as much again), the old bytes
    /// copied. Null if there is no memory.
    pub extern "C" fn ki_region_grow(r: *mut Region, p: *mut u8, old: u64, new: u64, align: u64) -> *mut u8 {
        if r.is_null() || new > (1u64 << 46) {
            return std::ptr::null_mut();
        }
        let rr = unsafe { &mut *r };
        let (old, new, al) = (old as usize, new as usize, (align as usize).max(1));
        if !p.is_null() && !rr.cur.is_null() && unsafe { p.add(old) } == rr.cur && new - old <= rr.left {
            rr.cur = unsafe { p.add(new) };
            rr.left -= new - old;
            return p;
        }
        let pad = (al - (rr.cur as usize) % al) % al;
        if rr.cur.is_null() || pad + new > rr.left {
            let n = (2 * new + al).max(CHUNK);
            let layout = match Layout::from_size_align(n, 16) {
                Ok(l) => l,
                Err(_) => return std::ptr::null_mut(),
            };
            let c = unsafe { alloc(layout) };
            if c.is_null() {
                return c;
            }
            rr.chunks.push((c, layout));
            rr.cur = c;
            rr.left = n;
        }
        let q = ki_region_alloc(r, new as u64, al as u64);
        if !q.is_null() && old > 0 {
            unsafe { std::ptr::copy_nonoverlapping(p, q, old) };
        }
        q
    }
    pub extern "C" fn ki_region_free(r: *mut Region) {
        if r.is_null() {
            return;
        }
        let r = unsafe { Box::from_raw(r) };
        for (p, l) in &r.chunks {
            unsafe { dealloc(*p, *l) };
        }
    }
    pub extern "C" fn ki_alloc(size: u64, align: u64) -> *mut u8 {
        let p = unsafe { alloc(Layout::from_size_align(size as usize, align as usize).unwrap()) };
        if p.is_null() {
            ki_abort(6);
        }
        p
    }
    pub extern "C" fn ki_free(p: *mut u8, size: u64, align: u64) {
        unsafe { dealloc(p, Layout::from_size_align(size as usize, align as usize).unwrap()) };
    }
    pub extern "C" fn ki_abort(code: i32) {
        let why = match code {
            1 => "integer overflow",
            2 => "array index out of bounds",
            3 => "division by zero",
            4 => "cast out of range",
            5 => "no match arm applies",
            6 => "out of memory",
            7 => "the condition of a function called through a value does not hold",
            _ => "unknown",
        };
        if ARGS.get().is_some() {
            // a program run by `ki run`: as a built program does
            use std::io::Write;
            let _ = std::io::stdout().flush();
            eprintln!("ki: aborted: {}", why);
        } else {
            println!("(aborted :code {} :msg \"{}\")", code, why);
        }
        std::process::exit(3);
    }

    #[repr(C)]
    pub struct Fat {
        pub ptr: *const u8,
        pub len: u64,
    }

    // The externs of the standard prelude; their Ki declarations must match these layouts:
    //   (deftype io-error :body (struct (code i32)))   (deftype file :univ lin :body (struct (fd i32)))
    pub extern "C" fn ki_fs_open(_p: *mut Region, path: *const Fat, ret: *mut i32, err: *mut i32) -> i32 {
        let path = unsafe { std::slice::from_raw_parts((*path).ptr, (*path).len as usize) };
        match std::fs::File::open(String::from_utf8_lossy(path).as_ref()) {
            Ok(f) => {
                unsafe { *ret = f.into_raw_fd() };
                0
            }
            Err(e) => {
                unsafe { *err = e.raw_os_error().unwrap_or(-1) };
                1
            }
        }
    }
    pub extern "C" fn ki_fs_read_all(r: *mut Region, _b: *mut Region, f: *const i32, ret: *mut Fat, err: *mut i32) -> i32 {
        let mut file = std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(*f) });
        let mut buf = vec![];
        if let Err(e) = file.read_to_end(&mut buf) {
            unsafe { *err = e.raw_os_error().unwrap_or(-1) };
            return 1;
        }
        let p = ki_region_alloc(r, buf.len().max(1) as u64, 1);
        if p.is_null() {
            return 2;
        }
        unsafe {
            std::ptr::copy_nonoverlapping(buf.as_ptr(), p, buf.len());
            *ret = Fat { ptr: p, len: buf.len() as u64 };
        }
        0
    }
    // Thin operating-system externs: what a compiler written in Ki needs and can itself implement
    // with bare system calls. Failure is a result above i64::MAX.
    //   (extern os-argc :in () :out (n u64) :eff (io))
    //   (extern os-arg :in ((i u64) (j u64)) :out (c u8) :eff (io))            byte j of argument i, 0 at its end
    //   (extern os-open :rgn (p) :in ((path (& p (arr u8))) (flags u64) (mode u64)) :out (fd u64) :eff (fs))
    //                                                                        path ends with a 0 byte; flags 0 = read, else create
    //   (extern os-read :rgn (b) :in ((fd u64) (buf (&! b (arr u8))) (at u64) (n u64)) :out (r u64) :eff (fs))
    //   (extern os-write :rgn (b) :in ((fd u64) (buf (& b (arr u8))) (at u64) (n u64)) :out (r u64) :eff (fs))
    //   (extern os-close :in ((fd u64)) :out (u unit) :eff (fs))
    //   (extern os-exit :in ((code u64)) :out (u unit) :eff (io))
    /// The command line a program run by `ki run` sees (empty for the operation run).
    pub static ARGS: std::sync::OnceLock<Vec<Vec<u8>>> = std::sync::OnceLock::new();
    pub extern "C" fn ki_os_argc() -> u64 {
        ARGS.get().map_or(0, |a| a.len() as u64)
    }
    pub extern "C" fn ki_os_arg(i: u64, j: u64) -> u8 {
        ARGS.get().and_then(|a| a.get(i as usize)).and_then(|s| s.get(j as usize)).copied().unwrap_or(0)
    }
    pub extern "C" fn ki_os_open(_p: *mut Region, path: *const Fat, flags: u64, mode: u64) -> u64 {
        use std::os::unix::fs::OpenOptionsExt;
        let bytes = unsafe { std::slice::from_raw_parts((*path).ptr, (*path).len as usize) };
        let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
        let name = String::from_utf8_lossy(&bytes[..end]).into_owned();
        let f = if flags == 0 {
            File::open(&name)
        } else {
            std::fs::OpenOptions::new().write(true).create(true).truncate(true).mode(mode as u32).open(&name)
        };
        f.map_or(u64::MAX, |f| f.into_raw_fd() as u64)
    }
    fn os_span(buf: *const Fat, at: u64, n: u64) -> Option<(*mut u8, usize)> {
        let (ptr, len) = unsafe { ((*buf).ptr as *mut u8, (*buf).len) };
        if at > len || n > len - at {
            return None;
        }
        Some((unsafe { ptr.add(at as usize) }, n as usize))
    }
    pub extern "C" fn ki_os_read(_b: *mut Region, fd: u64, buf: *const Fat, at: u64, n: u64) -> u64 {
        use std::io::Read;
        let Some((p, n)) = os_span(buf, at, n) else { return u64::MAX };
        let mut f = std::mem::ManuallyDrop::new(unsafe { File::from_raw_fd(fd as i32) });
        f.read(unsafe { std::slice::from_raw_parts_mut(p, n) }).map_or(u64::MAX, |k| k as u64)
    }
    pub extern "C" fn ki_os_write(_b: *mut Region, fd: u64, buf: *const Fat, at: u64, n: u64) -> u64 {
        use std::io::Write;
        let Some((p, n)) = os_span(buf, at, n) else { return u64::MAX };
        let mut f = std::mem::ManuallyDrop::new(unsafe { File::from_raw_fd(fd as i32) });
        f.write(unsafe { std::slice::from_raw_parts(p, n) }).map_or(u64::MAX, |k| k as u64)
    }
    extern "C" {
        fn socket(domain: i32, ty: i32, proto: i32) -> i32;
        fn setsockopt(fd: i32, level: i32, name: i32, val: *const u8, len: u32) -> i32;
        fn bind(fd: i32, addr: *const u8, len: u32) -> i32;
        fn listen(fd: i32, backlog: i32) -> i32;
        fn accept(fd: i32, addr: *mut u8, len: *mut u32) -> i32;
    }
    /// (extern os-sock :in () :out (fd u64) :eff (fs)): a TCP socket (IPv4) with SO_REUSEADDR; 2^64 - 1 if none
    pub extern "C" fn ki_os_sock() -> u64 {
        let fd = unsafe { socket(2, 1, 0) };
        if fd < 0 {
            return u64::MAX;
        }
        let one: i32 = 1;
        unsafe { setsockopt(fd, 1, 2, &one as *const i32 as *const u8, 4) };
        fd as u64
    }
    /// (extern os-serve :in ((fd u64) (sa u64)) :out (r u64) :eff (fs)): bind to the sockaddr_in whose first 8 bytes
    /// are sa (family, port, address; lib/net.ki makes it), then listen; 0, or 2^64 - 1 if either fails
    pub extern "C" fn ki_os_serve(fd: u64, sa: u64) -> u64 {
        let mut a = [0u8; 16];
        a[..8].copy_from_slice(&sa.to_le_bytes());
        if unsafe { bind(fd as i32, a.as_ptr(), 16) } < 0 || unsafe { listen(fd as i32, 128) } < 0 {
            return u64::MAX;
        }
        0
    }
    /// (extern os-take :in ((fd u64)) :out (c u64) :eff (fs)): the next connection (accept); 2^64 - 1 if none
    pub extern "C" fn ki_os_take(fd: u64) -> u64 {
        let c = unsafe { accept(fd as i32, std::ptr::null_mut(), std::ptr::null_mut()) };
        if c < 0 { u64::MAX } else { c as u64 }
    }
    //   (extern os-rm :rgn (p) :in ((path (& p (arr u8)))) :out (r u64) :eff (fs)): 0, or 2^64 - errno
    pub extern "C" fn ki_os_rm(_p: *mut Region, path: *const Fat) -> u64 {
        let bytes = unsafe { std::slice::from_raw_parts((*path).ptr, (*path).len as usize) };
        let end = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
        let name = String::from_utf8_lossy(&bytes[..end]).into_owned();
        std::fs::remove_file(&name).map_or(u64::MAX, |_| 0)
    }
    //   (extern os-exec :in ((fd u64) (from u64)) :out (r u64) :eff (fs)): the program becomes the one in the open
    //   file fd, given the arguments from number from - 1 on (that one as its name); back only if it cannot
    pub extern "C" fn ki_os_exec(fd: u64, from: u64) -> u64 {
        use std::os::unix::process::CommandExt;
        let args: Vec<String> = ARGS.get().map_or(vec![], |a| a.iter().map(|s| String::from_utf8_lossy(s).into_owned()).collect());
        let k = (from as usize).saturating_sub(1);
        let mut c = std::process::Command::new(format!("/proc/self/fd/{}", fd));
        if k < args.len() {
            c.arg0(&args[k]).args(&args[k + 1..]);
        }
        let e = c.exec();
        (-(e.raw_os_error().unwrap_or(1) as i64)) as u64
    }
    pub extern "C" fn ki_os_close(fd: u64) {
        drop(unsafe { File::from_raw_fd(fd as i32) });
    }
    /// (extern os-put :in ((c u64)) :out (u unit) :eff (io)): one byte to the error stream
    pub extern "C" fn ki_os_put(c: u64) {
        use std::io::Write;
        let _ = std::io::stderr().write_all(&[c as u8]);
    }
    pub extern "C" fn ki_os_exit(code: u64) {
        std::process::exit(code as i32);
    }
    /// (extern fs-write :rgn (p b) :in ((path (& p str)) (data (& b (arr u8))) (n u64)) :out (u unit) :eff (fs (err io-error)))
    /// Writes the first n bytes; the file is created executable.
    pub extern "C" fn ki_fs_write(_p: *mut Region, _b: *mut Region, path: *const Fat, data: *const Fat, n: u64, err: *mut i32) -> i32 {
        use std::io::Write;
        use std::os::unix::fs::OpenOptionsExt;
        let (path, data) = unsafe { (std::slice::from_raw_parts((*path).ptr, (*path).len as usize), &*data) };
        let bytes = unsafe { std::slice::from_raw_parts(data.ptr, n.min(data.len) as usize) };
        let r = std::fs::OpenOptions::new().write(true).create(true).truncate(true).mode(0o755)
            .open(String::from_utf8_lossy(path).as_ref()).and_then(|mut f| f.write_all(bytes));
        match r {
            Ok(()) => 0,
            Err(e) => {
                unsafe { *err = e.raw_os_error().unwrap_or(-1) };
                1
            }
        }
    }
    pub extern "C" fn ki_fs_close(f: *const i32) {
        drop(unsafe { std::fs::File::from_raw_fd(*f) });
    }
    // Numbers with a point, as the processor has them (each also in kic):
    //   (extern f64-bits :in ((x f64)) :out (r u64) :eff ())   the bits of x; bits-f64 back; f32-bits, bits-f32 with u32
    //   (extern f64-sqrt :in ((x f64)) :out (r f64) :eff ())   f32-sqrt; f64-fma a b c: a b + c rounded once; f32-fma
    //   (extern os-clock :in () :out (ns u64) :eff (io))       a monotonic clock, in nanoseconds
    pub extern "C" fn ki_f64_bits(x: f64) -> u64 {
        x.to_bits()
    }
    pub extern "C" fn ki_bits_f64(u: u64) -> f64 {
        f64::from_bits(u)
    }
    pub extern "C" fn ki_f32_bits(x: f32) -> u32 {
        x.to_bits()
    }
    pub extern "C" fn ki_bits_f32(u: u32) -> f32 {
        f32::from_bits(u)
    }
    pub extern "C" fn ki_f64_sqrt(x: f64) -> f64 {
        x.sqrt()
    }
    pub extern "C" fn ki_f32_sqrt(x: f32) -> f32 {
        x.sqrt()
    }
    pub extern "C" fn ki_f64_fma(a: f64, b: f64, c: f64) -> f64 {
        a.mul_add(b, c)
    }
    pub extern "C" fn ki_f32_fma(a: f32, b: f32, c: f32) -> f32 {
        a.mul_add(b, c)
    }
    extern "C" {
        fn clock_gettime(clk: i32, ts: *mut [i64; 2]) -> i32;
    }
    extern "C" {
        fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    }
    /// (dot a b) over n elements: four lanes, lane k the sum of a[i] b[i] for i = k mod 4 below n - n mod 4 (each product
    /// rounded, then added), then (s0 + s1) + (s2 + s3), then the rest one by one: so in every implementation
    pub extern "C" fn ki_dot(a: *const f32, b: *const f32, n: u64) -> f32 {
        let (a, b) = unsafe { (std::slice::from_raw_parts(a, n as usize), std::slice::from_raw_parts(b, n as usize)) };
        let m = a.len() - a.len() % 4;
        let mut s = [0.0f32; 4];
        for i in (0..m).step_by(4) {
            for k in 0..4 {
                let p = a[i + k] * b[i + k];
                s[k] += p;
            }
        }
        let mut r = (s[0] + s[1]) + (s[2] + s[3]);
        for i in m..a.len() {
            let p = a[i] * b[i];
            r += p;
        }
        r
    }
    /// (map-file r fd off n): the n bytes of file fd from off, mapped privately; null if the file is shorter or mmap fails
    pub extern "C" fn ki_map_file(fd: u64, off: u64, n: u64) -> *mut u8 {
        use std::os::unix::io::FromRawFd;
        let none = std::ptr::null_mut();
        if n == 0 || fd > i32::MAX as u64 {
            return none;
        }
        let f = std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(fd as i32) });
        let size = match f.metadata() {
            Ok(m) => m.len(),
            Err(_) => return none,
        };
        if off > size || size - off < n {
            return none;
        }
        let pg = off & 4095;
        let p = unsafe { mmap(none, (pg + n) as usize, 3, 2, fd as i32, (off - pg) as i64) };
        if p as isize == -1 { none } else { unsafe { p.add(pg as usize) } }
    }
    pub extern "C" fn ki_os_clock() -> u64 {
        let mut ts = [0i64; 2];
        unsafe { clock_gettime(1, &mut ts) };
        (ts[0] as u64).wrapping_mul(1_000_000_000).wrapping_add(ts[1] as u64)
    }
    pub extern "C" fn ki_print_u64(x: u64) {
        println!("{}", x);
    }
    pub extern "C" fn ki_print_i64(x: i64) {
        println!("{}", x);
    }
    /// (extern print-str :rgn (p) :in ((s (& p str))) :out (u unit) :eff (io)): the string and a newline
    pub extern "C" fn ki_print_str(_p: *mut Region, s: *const Fat) {
        let b = unsafe { std::slice::from_raw_parts((*s).ptr, (*s).len as usize) };
        println!("{}", String::from_utf8_lossy(b));
    }

    pub fn symbols() -> Vec<(&'static str, *const u8)> {
        vec![
            ("ki_region_new", ki_region_new as *const u8),
            ("ki_region_alloc", ki_region_alloc as *const u8),
            ("ki_region_grow", ki_region_grow as *const u8),
            ("ki_region_free", ki_region_free as *const u8),
            ("ki_alloc", ki_alloc as *const u8),
            ("ki_free", ki_free as *const u8),
            ("ki_abort", ki_abort as *const u8),
            ("ki_fs_open", ki_fs_open as *const u8),
            ("ki_fs_read_all", ki_fs_read_all as *const u8),
            ("ki_fs_close", ki_fs_close as *const u8),
            ("ki_fs_write", ki_fs_write as *const u8),
            ("ki_os_argc", ki_os_argc as *const u8),
            ("ki_os_arg", ki_os_arg as *const u8),
            ("ki_os_open", ki_os_open as *const u8),
            ("ki_os_read", ki_os_read as *const u8),
            ("ki_os_write", ki_os_write as *const u8),
            ("ki_os_close", ki_os_close as *const u8),
            ("ki_os_rm", ki_os_rm as *const u8),
            ("ki_os_exec", ki_os_exec as *const u8),
            ("ki_os_exit", ki_os_exit as *const u8),
            ("ki_os_put", ki_os_put as *const u8),
            ("ki_os_sock", ki_os_sock as *const u8),
            ("ki_os_serve", ki_os_serve as *const u8),
            ("ki_os_take", ki_os_take as *const u8),
            ("ki_f64_bits", ki_f64_bits as *const u8),
            ("ki_bits_f64", ki_bits_f64 as *const u8),
            ("ki_f32_bits", ki_f32_bits as *const u8),
            ("ki_bits_f32", ki_bits_f32 as *const u8),
            ("ki_f64_sqrt", ki_f64_sqrt as *const u8),
            ("ki_f32_sqrt", ki_f32_sqrt as *const u8),
            ("ki_f64_fma", ki_f64_fma as *const u8),
            ("ki_f32_fma", ki_f32_fma as *const u8),
            ("ki_os_clock", ki_os_clock as *const u8),
            ("ki_map_file", ki_map_file as *const u8),
            ("ki_dot", ki_dot as *const u8),
            ("ki_print_u64", ki_print_u64 as *const u8),
            ("ki_print_i64", ki_print_i64 as *const u8),
            ("ki_print_str", ki_print_str as *const u8),
        ]
    }
}

// ---- operations ------------------------------------------------------------------

fn isa(pic: bool) -> Res<cranelift_codegen::isa::OwnedTargetIsa> {
    let mut fb = settings::builder();
    fb.set("opt_level", "speed").map_err(|e| e.to_string())?;
    if pic {
        fb.set("is_pic", "true").map_err(|e| e.to_string())?;
    }
    cranelift_native::builder().map_err(|e| e.to_string())?.finish(settings::Flags::new(fb)).map_err(|e| e.to_string())
}

/// The JIT lives as long as the session: definitions are immutable, so compiled code is never invalidated.
pub struct Jit {
    gen: Gen<JITModule>,
    trampolines: HashMap<String, FuncId>,
}

fn new_jit() -> Res<Jit> {
    let mut jb = JITBuilder::with_isa(isa(false)?, default_libcall_names());
    for (name, ptr) in rt::symbols() {
        jb.symbol(name, ptr);
    }
    Ok(Jit { gen: Gen::new(JITModule::new(jb)), trampolines: HashMap::new() })
}

fn cerr<T>(msg: String) -> Result<T, OpError> {
    operr("E-COMPILE", &msg)
}

fn target(s: &mut Session, x: &Tree) -> Result<String, OpError> {
    let h = s.h(x)?;
    let c = s.check(&h);
    if s.store.objects[&h].head() != Some("defn") {
        return operr("E-COMPILE", "only defn definitions can be compiled");
    }
    if c.status != "checked" {
        return operr("E-COMPILE-DRAFT", "a draft cannot be compiled; fix its errors and fill its holes first");
    }
    if !sig_of(&s.store, &h).gen.is_empty() {
        return operr("E-COMPILE", "a generic function is compiled through its callers; run a non-generic wrapper");
    }
    Ok(h)
}

/// fn(args: *const u64, ret: *mut u8, err: *mut u8) -> i32
fn trampoline<M: Module>(g: &mut Gen<M>, s: &Session, h: &str, fid: FuncId, export: Option<&str>) -> Res<FuncId> {
    let sig = sig_of(&s.store, h);
    let tys = Tys(&s.store);
    let mut ts = g.m.make_signature();
    ts.params.extend([AbiParam::new(PTR), AbiParam::new(PTR), AbiParam::new(PTR)]);
    ts.returns.push(AbiParam::new(types::I32));
    let tid = match export {
        Some(n) => g.m.declare_function(n, Linkage::Export, &ts),
        None => g.m.declare_anonymous_function(&ts),
    }
    .map_err(|e| e.to_string())?;
    let mut ctx = g.m.make_context();
    ctx.func.signature = ts;
    let mut fctx = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let (args, ret, err) = (b.block_params(entry)[0], b.block_params(entry)[1], b.block_params(entry)[2]);
        let f = MemFlagsData::new();
        let (mut cl, mut k) = (vec![], 0);
        for _ in &sig.rgn {
            cl.push(b.ins().load(PTR, f, args, 8 * k));
            k += 1;
        }
        for p in &sig.params {
            match tys.rep(p)? {
                Rep::Unit => {}
                Rep::S(ty) => {
                    cl.push(b.ins().load(ty, f, args, 8 * k));
                    k += 1;
                }
                Rep::M(..) => {
                    cl.push(b.ins().load(PTR, f, args, 8 * k));
                    k += 1;
                }
            }
        }
        let rrep = tys.rep(&sig.out)?;
        let fallible = sig.eff.iter().any(|e| e.head() == Some("err"));
        let by_out = matches!(rrep, Rep::M(..)) || (fallible && rrep != Rep::Unit);
        if by_out {
            cl.push(ret);
        }
        if fallible {
            cl.push(err);
        }
        let fr = g.m.declare_func_in_func(fid, b.func);
        let call = b.ins().call(fr, &cl);
        let res = b.inst_results(call).first().copied();
        let tag = if fallible {
            res.ok_or("internal: no tag")?
        } else {
            if let (Rep::S(_), false, Some(x)) = (rrep, by_out, res) {
                b.ins().store(f, x, ret, 0);
            }
            b.ins().iconst(types::I32, 0)
        };
        b.ins().return_(&[tag]);
        b.seal_all_blocks();
        let cfg = g.m.target_config();
        b.finalize(cfg);
    }
    g.m.define_function(tid, &mut ctx).map_err(|e| format!("code generation failed: {:?}", e))?;
    Ok(tid)
}

/// Read a value of type t from memory as a tree.
/// What a value of type t at p is, as a tree: the result of (run ...). Arrays show their first 64 elements, and a value
/// nested deeper than 64 (a long list through own, say) shows as ... there: the tree, its text and its dropping stay
/// within the stack however long the value is.
fn read_value(s: &Session, t: &Tree, p: *const u8) -> Tree {
    read_value_at(s, t, p, 0)
}

fn read_value_at(s: &Session, t: &Tree, p: *const u8, depth: usize) -> Tree {
    let tys = Tys(&s.store);
    if depth > 64 {
        return sym("...");
    }
    unsafe {
        if let Some(n) = t.s() {
            return match n {
                "bool" => sym(if *p != 0 { "true" } else { "false" }),
                "i8" => Tree::Int(*(p as *const i8) as i128),
                "u8" => Tree::Int(*p as i128),
                "i16" => Tree::Int((p as *const i16).read_unaligned() as i128),
                "u16" => Tree::Int((p as *const u16).read_unaligned() as i128),
                "i32" => Tree::Int((p as *const i32).read_unaligned() as i128),
                "u32" => Tree::Int((p as *const u32).read_unaligned() as i128),
                "i64" => Tree::Int((p as *const i64).read_unaligned() as i128),
                "u64" => Tree::Int((p as *const u64).read_unaligned() as i128),
                "f32" => Tree::Float((p as *const f32).read_unaligned() as f64),
                "f64" => Tree::Float((p as *const f64).read_unaligned()),
                "unit" => list(vec![]),
                _ => sym(n),
            };
        }
        if t.head_in(&["&", "&!"]) && unsized_ty(t.at(2)) {
            let fat = (p as *const rt::Fat).read_unaligned();
            let inner = t.at(2);
            if inner.is("str") {
                return st(&String::from_utf8_lossy(std::slice::from_raw_parts(fat.ptr, fat.len as usize)));
            }
            let size = tys.size_align(inner.at(1)).map(|x| x.0).unwrap_or(1) as usize;
            let mut v = vec![sym("arr")];
            for i in 0..(fat.len as usize).min(64) {
                v.push(read_value_at(s, inner.at(1), fat.ptr.add(i * size), depth + 1));
            }
            if fat.len > 64 {
                v.push(sym("..."));
            }
            return list(v);
        }
        if t.head_in(&["&", "&!", "own"]) {
            let q = (p as *const *const u8).read_unaligned();
            return read_value_at(s, t.at(t.len() - 1), q, depth + 1);
        }
        if let Some((h, args)) = user(t) {
            if let Some(d) = decl_of(&s.store, &h) {
                let (head, fields) = if d.kind == "enum" {
                    let tag = (p as *const i32).read_unaligned() as usize;
                    let name = d.items.get(tag).map(|x| x.0.clone()).unwrap_or_default();
                    let start = tys.payload_off(&h, &args).unwrap_or(4);
                    (rf(&h, Some(&name)), tys.fields_of(&h, &args, Some((&name, start))).map(|x| x.0).unwrap_or_default())
                } else {
                    (rf(&h, None), tys.fields_of(&h, &args, None).map(|x| x.0).unwrap_or_default())
                };
                if fields.is_empty() && d.kind == "enum" {
                    return head;
                }
                let mut v = vec![head];
                for (off, ft) in fields {
                    v.push(read_value_at(s, &ft, p.add(off as usize), depth + 1));
                }
                return list(v);
            }
        }
    }
    sym("?")
}

fn op_run(s: &mut Session, op: &Tree) -> Result<Tree, OpError> {
    let h = target(s, op.at(1))?;
    let sig = sig_of(&s.store, &h);
    let args = op.tail(2);
    if args.len() != sig.params.len() {
        return operr("E-RUN-ARGS", &format!("the function takes {} arguments, {} given", sig.params.len(), args.len()));
    }
    let mut jit = match s.jit.take() {
        Some(j) => j,
        None => Box::new(new_jit().or_else(cerr)?),
    };
    let built = (|| -> Res<FuncId> {
        let fid = jit.gen.instance(s, &h, &[], None, !has_pre(s, &h))?;
        jit.gen.drain(s, false)?;
        if let Some(t) = jit.trampolines.get(&h) {
            return Ok(*t);
        }
        let t = trampoline(&mut jit.gen, s, &h, fid, None)?;
        jit.trampolines.insert(h.clone(), t);
        Ok(t)
    })();
    let tid = match built {
        Ok(t) => t,
        Err(e) => {
            // the module may hold half-declared functions: start a fresh JIT next time
            return cerr(e);
        }
    };
    if let Err(e) = jit.gen.m.finalize_definitions() {
        return cerr(e.to_string());
    }
    let code = jit.gen.m.get_finalized_function(tid);
    // marshal the arguments
    let tys = Tys(&s.store);
    let mut slots: Vec<u64> = vec![];
    let mut keep: Vec<Box<rt::Fat>> = vec![];
    let mut regions = vec![];
    for _ in &sig.rgn {
        let r = rt::ki_region_new();
        regions.push(r);
        slots.push(r as u64);
    }
    for (a, t) in args.iter().zip(sig.params.iter()) {
        let bad = || operr::<()>("E-RUN-ARGS", &format!("argument {} does not fit the parameter type {}", show(a, None, false), show(t, None, false)));
        match (a, t.s()) {
            (Tree::Int(i), Some(n)) if crate::schema::int_range(n).is_some() => {
                let (lo, hi) = crate::schema::int_range(n).unwrap();
                if *i < lo || *i > hi {
                    bad()?;
                }
                slots.push(*i as i64 as u64);
            }
            (Tree::Float(x), Some("f64")) => slots.push(x.to_bits()),
            (Tree::Float(x), Some("f32")) => slots.push((*x as f32).to_bits() as u64),
            (Tree::Sym(b), Some("bool")) if &**b == "true" || &**b == "false" => slots.push((&**b == "true") as u64),
            (Tree::Str(text), None) if t.head() == Some("&") && t.at(2).is("str") => {
                let bytes: &'static [u8] = Box::leak(text.as_bytes().to_vec().into_boxed_slice());
                keep.push(Box::new(rt::Fat { ptr: bytes.as_ptr(), len: bytes.len() as u64 }));
                slots.push(&**keep.last().unwrap() as *const rt::Fat as u64);
            }
            (Tree::List(v), Some("unit")) if v.is_empty() => {}
            _ => bad()?,
        }
    }
    slots.push(0);
    let errs: Vec<Tree> = err_types(&sig.eff, &Sub::new());
    let size = |t: &Tree| tys.size_align(t).map(|x| x.0 as usize).unwrap_or(8);
    let mut ret = vec![0u64; size(&sig.out) / 8 + 2];
    let mut err = vec![0u64; errs.iter().map(size).max().unwrap_or(0) / 8 + 2];
    let f: extern "C" fn(*const u64, *mut u8, *mut u8) -> i32 = unsafe { std::mem::transmute(code) };
    let tag = f(slots.as_ptr(), ret.as_mut_ptr() as *mut u8, err.as_mut_ptr() as *mut u8);
    let out = if tag == 0 {
        list(vec![sym("returned"), read_value(s, &sig.out, ret.as_ptr() as *const u8)])
    } else {
        let et = &errs[(tag as usize - 1).min(errs.len() - 1)];
        let shown = match et {
            Tree::List(v) if v.len() == 1 => v[0].clone(),
            _ => et.clone(),
        };
        list(vec![sym("raised"), shown, read_value(s, et, err.as_ptr() as *const u8)])
    };
    for r in regions {
        rt::ki_region_free(r);
    }
    s.jit = Some(jit);
    Ok(out)
}

fn op_ir(s: &mut Session, op: &Tree) -> Result<Tree, OpError> {
    let h = target(s, op.at(1))?;
    let mut g = new_jit().or_else(cerr)?.gen;
    let trust = !has_pre(s, &h);
    let r = g.instance(s, &h, &[], None, trust).and_then(|_| g.drain(s, true));
    r.or_else(cerr)?;
    let mut v = vec![sym("ir")];
    v.extend(g.ir.iter().map(|x| st(x)));
    Ok(list(v))
}

fn op_build(s: &mut Session, op: &Tree) -> Result<Tree, OpError> {
    let out = match op.at(op.len() - 1) {
        Tree::Str(p) if op.len() >= 3 => p.to_string(),
        _ => return operr("E-OP-ARGS", "usage: (build name... \"out.o\")"),
    };
    let ob = ObjectBuilder::new(isa(true).or_else(cerr)?, "ki", default_libcall_names()).map_err(|e| e.to_string()).or_else(cerr)?;
    let mut g = Gen::new(ObjectModule::new(ob));
    let mut exported = vec![];
    for x in &op.items()[1..op.len() - 1] {
        let h = target(s, x)?;
        let name = s.store.objects[&h].at(1).s().unwrap_or("f").replace(|c: char| !c.is_ascii_alphanumeric(), "_");
        let trust = !has_pre(s, &h);
        g.instance(s, &h, &[], Some(&name), trust).or_else(cerr)?;
        exported.push(sym(&name));
    }
    g.drain(s, false).or_else(cerr)?;
    let bytes = g.m.finish().emit().map_err(|e| e.to_string()).or_else(cerr)?;
    std::fs::write(&out, &bytes).map_err(|e| e.to_string()).or_else(cerr)?;
    Ok(list(vec![sym("built"), st(&out), kw(":bytes"), int(bytes.len()), kw(":exports"), list(exported)]))
}

/// For `ki build`: an object file with the function h and everything it calls, entered through
/// `int32_t ki_entry(const uint64_t *args, void *ret, void *err)` (the trampoline of `run`).
pub fn build_program(s: &mut Session, h: &str, out: &str) -> Res<()> {
    let ob = ObjectBuilder::new(isa(true)?, "ki", default_libcall_names()).map_err(|e| e.to_string())?;
    let mut g = Gen::new(ObjectModule::new(ob));
    let fid = g.instance(s, h, &[], None, !has_pre(s, h))?;
    trampoline(&mut g, s, h, fid, Some("ki_entry"))?;
    g.drain(s, false)?;
    let bytes = g.m.finish().emit().map_err(|e| e.to_string())?;
    std::fs::write(out, &bytes).map_err(|e| e.to_string())
}

/// Size in bytes of a value of type t (for the C side of `ki build`).
pub fn size_of(s: &Session, t: &Tree) -> u64 {
    Tys(&s.store).size_align(t).map(|x| x.0 as u64).unwrap_or(8)
}

pub fn op(s: &mut Session, op: &Tree) -> Result<Tree, OpError> {
    match op.head() {
        Some("run") => op_run(s, op),
        Some("ir") => op_ir(s, op),
        _ => op_build(s, op),
    }
}
