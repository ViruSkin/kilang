//! S-expression trees: atoms, reader, printer, node paths.
use std::rc::Rc;

pub type Path = Vec<usize>;
pub const SHORT: usize = 10;

#[derive(Debug)]
pub struct RefData {
    pub hash: String,
    pub member: Option<String>,
    /// print the hash even when a name is bound to it
    pub exact: bool,
}

#[derive(Clone, Debug)]
pub enum Tree {
    Int(i128),
    Float(f64),
    Sym(Rc<str>),
    /// keyword; the leading colon is part of the string
    Kw(Rc<str>),
    Str(Rc<str>),
    Ref(Rc<RefData>),
    List(Rc<Vec<Tree>>),
    /// unification variable (checker only)
    Var(u32),
    /// effect set, kept sorted (checker only)
    Set(Rc<Vec<Tree>>),
}
use Tree::*;

impl PartialEq for Tree {
    fn eq(&self, o: &Tree) -> bool {
        match (self, o) {
            (Int(a), Int(b)) => a == b,
            (Float(a), Float(b)) => a == b,
            (Sym(a), Sym(b)) | (Kw(a), Kw(b)) | (Str(a), Str(b)) => a == b,
            (Ref(a), Ref(b)) => a.hash == b.hash && a.member == b.member,
            (List(a), List(b)) | (Set(a), Set(b)) => a == b,
            (Var(a), Var(b)) => a == b,
            _ => false,
        }
    }
}

pub fn sym(s: &str) -> Tree {
    Sym(Rc::from(s))
}
pub fn kw(s: &str) -> Tree {
    Kw(Rc::from(s))
}
pub fn st(s: &str) -> Tree {
    Str(Rc::from(s))
}
pub fn int(i: usize) -> Tree {
    Int(i as i128)
}
pub fn list(v: Vec<Tree>) -> Tree {
    List(Rc::new(v))
}
pub fn rf(hash: &str, member: Option<&str>) -> Tree {
    Ref(Rc::new(RefData { hash: hash.to_string(), member: member.map(|m| m.to_string()), exact: false }))
}
/// a reference that is always printed as a hash
pub fn rfx(hash: &str) -> Tree {
    Ref(Rc::new(RefData { hash: hash.to_string(), member: None, exact: true }))
}
pub fn mkset(mut v: Vec<Tree>) -> Tree {
    v.sort_by_key(|x| show(x, None, true));
    v.dedup();
    Set(Rc::new(v))
}

struct Nil(Tree);
// SAFETY: the value is the Int variant, which holds no Rc; it is never mutated.
unsafe impl Sync for Nil {}
static NIL: Nil = Nil(Tree::Int(-1));

impl Tree {
    pub fn as_list(&self) -> Option<&[Tree]> {
        match self {
            List(v) => Some(v),
            _ => None,
        }
    }
    pub fn items(&self) -> &[Tree] {
        match self {
            List(v) | Set(v) => v,
            _ => &[],
        }
    }
    pub fn is_list(&self) -> bool {
        matches!(self, List(_))
    }
    pub fn len(&self) -> usize {
        self.items().len()
    }
    pub fn at(&self, i: usize) -> &Tree {
        self.items().get(i).unwrap_or(&NIL.0)
    }
    pub fn s(&self) -> Option<&str> {
        match self {
            Sym(s) => Some(s),
            _ => None,
        }
    }
    pub fn is(&self, name: &str) -> bool {
        matches!(self, Sym(s) if &**s == name)
    }
    pub fn is_kw(&self, name: &str) -> bool {
        matches!(self, Kw(s) if &**s == name)
    }
    pub fn is_sym(&self) -> bool {
        matches!(self, Sym(_))
    }
    pub fn head(&self) -> Option<&str> {
        match self {
            List(v) => v.first().and_then(|h| h.s()),
            _ => None,
        }
    }
    pub fn head_in(&self, names: &[&str]) -> bool {
        self.head().map_or(false, |h| names.contains(&h))
    }
    pub fn rf(&self) -> Option<&RefData> {
        match self {
            Ref(r) => Some(r),
            _ => None,
        }
    }
    pub fn tail(&self, from: usize) -> &[Tree] {
        let it = self.items();
        if from <= it.len() {
            &it[from..]
        } else {
            &[]
        }
    }
}

pub struct ParseError {
    pub msg: String,
    pub pos: usize,
}

fn err<T>(msg: &str, pos: usize) -> Result<T, ParseError> {
    Err(ParseError { msg: msg.to_string(), pos })
}

fn json_decode(body: &[char]) -> Option<String> {
    let mut out = String::new();
    let mut i = 0;
    let hex4 = |i: usize| -> Option<u32> {
        if i + 4 > body.len() {
            return None;
        }
        let s: String = body[i..i + 4].iter().collect();
        if !s.chars().all(|c| c.is_ascii_hexdigit()) {
            return None;
        }
        u32::from_str_radix(&s, 16).ok()
    };
    while i < body.len() {
        let c = body[i];
        if c != '\\' {
            out.push(c);
            i += 1;
            continue;
        }
        let e = *body.get(i + 1)?;
        i += 2;
        match e {
            '"' => out.push('"'),
            '\\' => out.push('\\'),
            '/' => out.push('/'),
            'b' => out.push('\u{8}'),
            'f' => out.push('\u{c}'),
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            'u' => {
                let mut cp = hex4(i)?;
                i += 4;
                if (0xD800..0xDC00).contains(&cp) && body.get(i) == Some(&'\\') && body.get(i + 1) == Some(&'u') {
                    let lo = hex4(i + 2)?;
                    if (0xDC00..0xE000).contains(&lo) {
                        cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
                        i += 6;
                    }
                }
                out.push(char::from_u32(cp)?);
            }
            _ => return None,
        }
    }
    Some(out)
}

pub fn json_encode(s: &str, ascii: bool) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if ascii && (c as u32) > 0x7f => {
                let mut buf = [0u16; 2];
                for u in c.encode_utf16(&mut buf) {
                    out.push_str(&format!("\\u{:04x}", u));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn is_int(s: &str) -> bool {
    let d = s.strip_prefix(|c| c == '+' || c == '-').unwrap_or(s);
    !d.is_empty() && d.chars().all(|c| c.is_ascii_digit())
}

fn is_float(s: &str) -> bool {
    let d = s.strip_prefix(|c| c == '+' || c == '-').unwrap_or(s);
    let (mant, exp) = match d.find(|c| c == 'e' || c == 'E') {
        Some(i) => (&d[..i], Some(&d[i + 1..])),
        None => (d, None),
    };
    let digits = |x: &str| !x.is_empty() && x.chars().all(|c| c.is_ascii_digit());
    let ok_mant = match mant.split_once('.') {
        Some((a, b)) => digits(a) && digits(b),
        None => false,
    };
    ok_mant && exp.map_or(true, |e| digits(e.strip_prefix(|c| c == '+' || c == '-').unwrap_or(e)))
}

fn atom(s: &str, pos: usize) -> Result<Tree, ParseError> {
    if is_int(s) {
        return match s.parse::<i128>() {
            Ok(i) => Ok(Int(i)),
            Err(_) => err("integer literal too large", pos),
        };
    }
    if is_float(s) {
        return Ok(Float(s.parse::<f64>().unwrap_or(0.0)));
    }
    if let Some(body) = s.strip_prefix('#') {
        let (h, m) = match body.split_once('.') {
            Some((h, m)) => (h, Some(m)),
            None => (body, None),
        };
        let ok = !h.is_empty() && h.chars().all(|c| c.is_ascii_lowercase() || ('2'..='7').contains(&c));
        if !ok || m == Some("") {
            return err(&format!("malformed hash reference {}", s), pos);
        }
        return Ok(rf(h, m));
    }
    if s.starts_with(':') {
        return Ok(kw(s));
    }
    Ok(sym(s))
}

pub fn parse_all(text: &str) -> Result<Vec<Tree>, ParseError> {
    let ch: Vec<char> = text.chars().collect();
    let n = ch.len();
    let mut pos = 0;
    let mut stack: Vec<Vec<Tree>> = vec![vec![]];
    let mut opens: Vec<usize> = vec![];
    while pos < n {
        let c = ch[pos];
        if c.is_whitespace() {
            pos += 1;
        } else if c == ';' {
            while pos < n && ch[pos] != '\n' {
                pos += 1;
            }
        } else if c == '(' {
            stack.push(vec![]);
            opens.push(pos);
            pos += 1;
        } else if c == ')' {
            if stack.len() == 1 {
                return err("unbalanced )", pos);
            }
            let done = stack.pop().unwrap();
            opens.pop();
            stack.last_mut().unwrap().push(list(done));
            pos += 1;
        } else if c == '"' {
            let mut j = pos + 1;
            loop {
                if j >= n {
                    return err("unexpected character or unterminated string", pos);
                }
                if ch[j] == '"' {
                    break;
                }
                if ch[j] == '\\' {
                    if j + 1 >= n || ch[j + 1] == '\n' {
                        return err("unexpected character or unterminated string", pos);
                    }
                    j += 2;
                } else {
                    j += 1;
                }
            }
            match json_decode(&ch[pos + 1..j]) {
                Some(s) => stack.last_mut().unwrap().push(st(&s)),
                None => return err("bad string escape", pos),
            }
            pos = j + 1;
        } else {
            let mut j = pos;
            while j < n && !ch[j].is_whitespace() && !"()\";".contains(ch[j]) {
                j += 1;
            }
            let s: String = ch[pos..j].iter().collect();
            let a = atom(&s, pos)?;
            stack.last_mut().unwrap().push(a);
            pos = j;
        }
    }
    if stack.len() > 1 {
        return err("missing ) for the ( opened here", *opens.last().unwrap());
    }
    Ok(stack.pop().unwrap())
}

pub fn parse(text: &str) -> Result<Tree, ParseError> {
    let mut ts = parse_all(text)?;
    if ts.len() != 1 {
        return err(&format!("expected exactly one form, got {}", ts.len()), 0);
    }
    Ok(ts.pop().unwrap())
}

pub type Namer<'a> = Option<&'a dyn Fn(&str) -> Option<String>>;

fn show_float(f: f64) -> String {
    let s = format!("{}", f);
    if s.contains('.') || s.contains('e') || s.contains("inf") || s.contains("NaN") {
        s
    } else {
        s + ".0"
    }
}

/// One-line text. namer: hash -> name. full: print whole hashes.
pub fn show(t: &Tree, namer: Namer, full: bool) -> String {
    match t {
        List(v) => {
            let mut parts: Vec<String> = Vec::with_capacity(v.len());
            if v.len() > 1 && v[0].is("@") && v[1].rf().is_some() {
                // addresses keep the precise hash
                parts.push("@".to_string());
                parts.push(show(&v[1], None, full));
                parts.extend(v[2..].iter().map(|x| show(x, namer, full)));
            } else {
                parts.extend(v.iter().map(|x| show(x, namer, full)));
            }
            format!("({})", parts.join(" "))
        }
        Ref(r) => {
            let name = match namer {
                Some(f) if !r.exact => f(&r.hash),
                _ => None,
            };
            let mut s = match name {
                Some(n) => n,
                None => format!("#{}", if full || r.hash.len() < SHORT { &r.hash[..] } else { &r.hash[..SHORT] }),
            };
            if let Some(m) = &r.member {
                if !m.is_empty() {
                    s.push('.');
                    s.push_str(m);
                }
            }
            s
        }
        Str(s) => json_encode(s, false),
        Set(v) => {
            let mut parts: Vec<String> = v.iter().map(|x| show(x, namer, full)).collect();
            parts.sort();
            format!("({})", parts.join(" "))
        }
        Int(i) => i.to_string(),
        Float(f) => show_float(*f),
        Sym(s) | Kw(s) => s.to_string(),
        Var(_) => "?".to_string(),
    }
}

pub fn pretty(t: &Tree, namer: Namer, width: usize, indent: usize) -> String {
    let s = show(t, namer, false);
    let v = match t {
        List(v) if !v.is_empty() => v,
        _ => return s,
    };
    if s.chars().count() + indent <= width {
        return s;
    }
    let pad = " ".repeat(indent + 2);
    let mut i = 1;
    let first = if v[0].is_list() {
        pretty(&v[0], namer, width, indent + 1)
    } else {
        let mut f = show(&v[0], namer, false);
        if v.len() > 1 && !matches!(v[1], List(_) | Kw(_)) {
            f.push(' ');
            f.push_str(&show(&v[1], namer, false));
            i = 2;
        }
        f
    };
    let mut lines = vec![format!("({}", first)];
    while i < v.len() {
        match &v[i] {
            Kw(k) if i + 1 < v.len() => {
                let inner = pretty(&v[i + 1], namer, width, indent + 3 + k.chars().count());
                lines.push(format!("{}{} {}", pad, k, inner));
                i += 2;
            }
            c => {
                lines.push(format!("{}{}", pad, pretty(c, namer, width, indent + 2)));
                i += 1;
            }
        }
    }
    lines.join("\n") + ")"
}

// ---- paths ----------------------------------------------------------------

/// Steps are child indexes or field keywords; returns child indexes.
pub fn raw_path(tree: &Tree, steps: &[Tree]) -> Result<Path, String> {
    let mut raw = vec![];
    let mut node = tree.clone();
    for s in steps {
        let items = match node.as_list() {
            Some(v) => v.to_vec(),
            None => return Err(format!("path goes through an atom at step {}", show(s, None, false))),
        };
        let i: i128 = match s {
            Kw(k) => match items.iter().position(|x| x.is_kw(k)) {
                Some(i) => i as i128 + 1,
                None => return Err(format!("no field {} here", k)),
            },
            Int(i) => *i,
            _ => return Err(format!("bad path step {}", show(s, None, false))),
        };
        if i < 0 || i >= items.len() as i128 {
            return Err(format!("index {} out of range (node has {} children)", i, items.len()));
        }
        raw.push(i as usize);
        node = items[i as usize].clone();
    }
    Ok(raw)
}

pub fn nice_path(tree: &Tree, raw: &[usize]) -> Vec<Tree> {
    let mut steps = vec![];
    let mut node = Some(tree.clone());
    for &i in raw {
        let items: Vec<Tree> = node.as_ref().map(|n| n.as_list().map(|v| v.to_vec()).unwrap_or_default()).unwrap_or_default();
        let is_field = node.as_ref().map_or(false, |n| n.is_list()) && i > 0 && i < items.len() && matches!(items[i - 1], Kw(_));
        steps.push(if is_field { items[i - 1].clone() } else { int(i) });
        node = if i < items.len() { Some(items[i].clone()) } else { None };
    }
    steps
}

pub fn get_at(tree: &Tree, raw: &[usize]) -> Tree {
    let mut t = tree;
    for &i in raw {
        t = t.at(i);
    }
    t.clone()
}

pub fn set_at(tree: &Tree, raw: &[usize], new: Tree) -> Tree {
    if raw.is_empty() {
        return new;
    }
    let mut v = tree.items().to_vec();
    let i = raw[0];
    v[i] = set_at(&v[i], &raw[1..], new);
    list(v)
}

pub fn del_at(tree: &Tree, raw: &[usize]) -> Tree {
    let (par, i) = (&raw[..raw.len() - 1], raw[raw.len() - 1]);
    let mut v = get_at(tree, par).items().to_vec();
    v.remove(i);
    set_at(tree, par, list(v))
}

pub fn ins_at(tree: &Tree, raw_parent: &[usize], i: i128, new: Tree) -> Result<Tree, String> {
    let parent = get_at(tree, raw_parent);
    if !parent.is_list() {
        return Err("cannot insert into an atom".to_string());
    }
    let mut v = parent.items().to_vec();
    if i < 0 || i > v.len() as i128 {
        return Err(format!("insert index {} out of range", i));
    }
    v.insert(i as usize, new);
    Ok(set_at(tree, raw_parent, list(v)))
}

/// Keyword fields of a definition: (value, child index); the last occurrence of a key wins.
pub struct Fields(Vec<(Rc<str>, Tree, usize)>);

impl Fields {
    pub fn get(&self, k: &str) -> Option<(&Tree, usize)> {
        self.0.iter().rev().find(|x| &*x.0 == k).map(|x| (&x.1, x.2))
    }
    pub fn has(&self, k: &str) -> bool {
        self.get(k).is_some()
    }
}

pub fn fields(t: &Tree) -> Fields {
    let v = t.items();
    let mut out = vec![];
    let mut i = 2;
    while i + 1 < v.len() {
        if let Kw(k) = &v[i] {
            out.push((k.clone(), v[i + 1].clone(), i + 1));
        }
        i += 2;
    }
    Fields(out)
}

pub fn is_hole(t: &Tree) -> bool {
    t.head() == Some("hole")
}

pub fn subtrees(t: &Tree) -> Vec<(Path, Tree)> {
    fn go(t: &Tree, p: &mut Path, out: &mut Vec<(Path, Tree)>) {
        out.push((p.clone(), t.clone()));
        if let List(v) = t {
            for (i, c) in v.iter().enumerate() {
                p.push(i);
                go(c, p, out);
                p.pop();
            }
        }
    }
    let mut out = vec![];
    go(t, &mut vec![], &mut out);
    out
}

pub fn pj(p: &[usize], more: &[usize]) -> Path {
    let mut v = p.to_vec();
    v.extend_from_slice(more);
    v
}
