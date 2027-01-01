import Ki.Expand
/-!
Is the text that `kic … why` writes, which `ki-check` starts from, the program that was written? `ki-check source PROG.ki TEXT LIB…`.

The source is read here from the files, with the modules it imports; its macros are expanded by `Ki.Expand`. Then both, source and text, are
brought to one form (`canon`: `cond`, `when`, a `let` with no body, several forms as a body, numbers to the base 16) and compared, definition
by definition (`rel`). They are the same but for

- the numbers in the names that templates make their own: one number of the source stands for one of the text;
- regions that the source leaves out: of a borrow, of a type, of a signature, `((rgn f r) x)` for `(f r x)`; effects that it leaves out.
  What is written in their place is checked with the types (`ki-check types`);
- the types of numbers that the source leaves out, of a value of `let` or `loop`: `(x 0)` for `(x (the u64 0))` (`relVal`). Those too are checked with the types;
- conditions the text adds: the invariants of types in `:pre` and `:post`, `:tinv` of loops; they are shown or checked as any other;
- closures. The text has functions in their place, and each is compared where the closure stands (`closure`): the function made of it is its body, with
  what it takes from around it as the first parameters, under the same names; the function it is given to is a copy that calls that one (`copyOf`). For a type
  of closures: the variant holds what is taken, the function `T%do` calls the function of that variant.

What the text has and the source does not: the functions `drop%T` (`dropFn`: they take a value apart and free its parts, nothing else), and those of the
runtime that stand for an `extern`; these are named. On trust: this file and `Ki.Expand`.
-/
namespace Ki.Source
open Ki.Read Ki.Expand

/-! ### One form -/

def at_ (xs : List S) : S := .l xs 0
def w (s : String) : S := .a s 0

def norm (x : String) : String :=
  if x.startsWith "\"" then match unstr x with | some b => (Expand.str b).getD x | none => x
  else match pointOf x with
  | some b => "\x02" ++ toString b
  | none => match wholeOf x with | some n => toString n | none => x

/-- A type as it is written, a space between its parts. -/
partial def flat : S → String
  | .a x _ => x
  | .l xs _ => "(" ++ " ".intercalate (xs.map flat) ++ ")"

/-- The number of a type in the file of a `load-fn` (`ty-hash` in kic.ki). -/
def keyOf (t : S) : Nat :=
  (flat t).toUTF8.foldl (fun h c => (h ^^^ c.toNat) * 1099511628211 % 2 ^ 64) 14695981039346656037 ||| 1

mutual
partial def seq (xs : List S) : S :=
  match xs with
  | [] => .l [] 0
  | .l [.a "let" _, .a x p, e] q :: r => .l [w "let", .a x p, canon e, seq r] q
  | [e] => canon e
  | e :: r =>
    let a := canon e; let b := seq r
    at_ (w "do" :: ((if a.head = "do" then a.kids.drop 1 else [a]) ++ (if b.head = "do" then b.kids.drop 1 else [b])))

partial def arms (k : Nat) (a : S) : S := .l ((a.kids.take k).map canon ++ [seq (a.kids.drop k)]) a.pos

partial def canon (s : S) : S :=
  match s with
  | .a x p => .a (norm x) p
  | .l (.a k q :: xs) p =>
    let e := xs.getD 0 default
    let keep (n : Nat) : S := .l (.a k q :: ((xs.take n).map canon ++ [seq (xs.drop n)])) p
    match k with
    | "do" => seq xs
    | "let" => match e with
      | .a x r => .l [w "let", .a x r, canon (xs.getD 1 default), seq (xs.drop 2)] p
      | .l bs _ => bs.foldr (fun b r => .l [w "let", b.kids.getD 0 default, canon (b.kids.getD 1 default), r] p) (seq (xs.drop 1))
    | "cond" => xs.foldr (fun a r => if (a.kids.getD 0 default).word = "else" then seq (a.kids.drop 1) else .l [w "if", canon (a.kids.getD 0 default), seq (a.kids.drop 1), r] a.pos) (.l [] 0)
    | "when" => .l [w "if", canon e, seq (xs.drop 1), .l [] 0] p
    | "if" => .l [w "if", canon e, canon (xs.getD 1 default), seq (xs.drop 2)] p
    | "loop" =>
      let rec go : List S → List S
        | .a f r :: v :: rest => if f = ":tinv" then go rest else if f.startsWith ":" then .a f r :: canon v :: go rest else [seq (.a f r :: v :: rest)]
        | r => [seq r]
      .l (.a k q :: .l (e.kids.map fun b => .l (b.kids.map canon) b.pos) e.pos :: go (xs.drop 1)) p
    | "region" => keep 1
    | "borrow" | "borrow!" | "obtain" => keep 2
    | "slice" | "split" => keep 4
    | "slice-as" => keep 5
    | "slice2" => keep 7
    | "fn" | "forall" | "exists" => keep 1
    | "match" => .l (.a k q :: canon e :: (xs.drop 1).map (arms 1)) p
    | "try" => .l (.a k q :: canon e :: (xs.drop 1).map (arms 2)) p
    | "load-key" => if xs.length = 1 then .l [w "the", w "u64", w (toString (keyOf e))] p else .l (.a k q :: xs.map canon) p
    | "publish" => canon e
    | "defn" =>
      let (a, b) := xs.span fun x => x.word != ":body"
      .l (.a k q :: (a.map canon ++ [w ":body", seq (b.drop 1)])) p
    | _ => .l (.a k q :: xs.map canon) p
  | .l xs p => .l (xs.map canon) p
end

/-! ### The files -/

partial def lookFor (dir : System.FilePath) (n : String) : IO (Option System.FilePath) := do
  let f := dir / "lib" / (n ++ ".ki")
  if ← f.pathExists then return some f
  match dir.parent with | some d => if d = dir then return none else lookFor d n | none => return none

/-- The definitions of a file: `(publish d)`, or `d` itself. -/
def tops (fs : List S) : List S := fs.flatMap fun f => match f with
  | .l [.a "publish" _, d] _ => [d]
  | .l (.a "import" _ :: _) _ => []
  | f => [f]

/-- The program, the last, its name empty, and before it the modules: of each its name, its definitions and what it imports. -/
partial def readAll (prog : System.FilePath) (libs : List System.FilePath) (more : List String) : IO (Except String (List (String × List S × List String))) := do
  let mut done : List String := []
  let mut out : List (String × List S × List String) := []
  let top := forms (← IO.FS.readBinFile prog)
  let names (fs : List S) := (fs.filter (·.head = "import")).flatMap fun f => (f.kids.drop 1).map S.word
  let mut todo := names top ++ more
  while !todo.isEmpty do
    let n := todo.headD ""; todo := todo.drop 1
    if done.contains n then continue
    done := n :: done
    let mut f ← lookFor ((← IO.FS.realPath prog).parent.getD ".") n
    for d in libs do if f.isNone && (← (d / (n ++ ".ki")).pathExists) then f := some (d / (n ++ ".ki"))
    match f with
    | none => if !more.contains n then return .error s!"no module {n}"
    | some file => let fs := forms (← IO.FS.readBinFile file); out := out ++ [(n, tops fs, names fs)]; todo := todo ++ names fs
  return .ok (out ++ [("", tops top, names top)])

/-! ### The comparison -/

/-- A closure that a function takes: the function made of it, and the names under which what it takes stands. -/
structure Clo where
  f : String
  taken : List String
  deriving Inhabited, BEq

structure Ctx where
  src : Defs
  txt : Std.HashMap String S
  /-- the functions of the text by what stands from `%c` on -/
  ends : Std.HashMap String String
  /-- the parameters that are closures -/
  clos : List (String × Clo) := []
  /-- the variables: what is one is no function of the program -/
  vars : List String := []

structure Seen where
  to : Std.HashMap String String := {}
  back : Std.HashMap String String := {}
  /-- what was compared as a copy for closures, or as the function of a type of closures -/
  done : Std.HashMap String (List (String × Clo)) := {}
  made : Nat := 0
  deriving Inhabited

abbrev R := ReaderT Ctx (ExceptT String (StateM Seen))

def bad {α} (s t : S) (why : String := "") : R α :=
  let cut (x : S) := let y := show_ x; if y.length > 160 then (y.take 160).toString ++ "…" else y
  throw s!"{why}{if why = "" then "" else ": "}{cut s}  is  {cut t}"

/-- A word cut where numbers of expansions stand: `kept-x%12y` is `kept-x`, `12`, `y`. -/
def pieces (s : String) : List String × List String :=
  match s.splitOn "%" with
  | [] => ([], [])
  | h :: r => r.foldl (fun (a, b) x => let d := (x.takeWhile Char.isDigit).toString; (a ++ [(x.drop d.length).toString], b ++ [d])) ([h], [])

def sameWord (s t : String) : R Bool := do
  if !s.contains '%' then return s = t
  let (a, m) := pieces s; let (b, n) := pieces t
  if a ≠ b || m.length ≠ n.length then return false
  for (x, y) in m.zip n do
    let st ← get
    match st.to.get? x, st.back.get? y with
    | none, none => set { st with to := st.to.insert x y, back := st.back.insert y x }
    | some y', some x' => if y' ≠ y || x' ≠ x then return false
    | _, _ => return false
  return true

def ins (d : S) : List S := ((field d ":in").map S.kids).getD []
def pname (p : S) : String := (p.kids.getD 0 default).word
def pty (p : S) : S := p.kids.getD 1 default
def isFnTy (t : S) : Bool := t.head = "fn"
def rgns (d : S) : Nat := (((field d ":rgn").map S.kids).getD []).length
/-- A type of closures: `(deftype T … :body (fn …))`. -/
def isCloTy (d : S) : Bool := d.head = "deftype" && ((field d ":body").map (·.head == "fn")).getD false

/-- Names that a pattern gives. -/
partial def patNames : S → List String | .a x _ => [x] | .l (_ :: ps) _ => ps.flatMap patNames | _ => []

/-- The conditions of `(and a b …)`. -/
partial def conj : S → List S
  | .l (.a "and" _ :: xs) _ => xs.flatMap conj
  | .a "true" _ => []
  | s => [s]

mutual

/-- A number written out, or an `if` or a `match` that gives one in every case (`lt-leaf` in kic.ki): nothing in it says of what type it is. -/
partial def bare (s : S) : Bool :=
  match s with
  | .a x _ => x.startsWith "\x02" || (wholeOf x).isSome
  | .l [.a "if" _, _, a, b] _ => bare a && bare b
  | .l (.a "match" _ :: _ :: as) _ => !as.isEmpty && as.all fun a => a.kids.length = 2 && bare (a.kids.getD 1 default)
  | _ => false

/-- A value of `let` or `loop`: the text says of what type a number is where the source does not. -/
partial def relVal (s t : S) : R Unit :=
  match t with
  | .l [.a "the" _, .a ty _, e] _ =>
    if bare s && ["u64", "u32", "u16", "u8", "i64", "i32", "i16", "i8", "f64", "f32"].contains ty then rel s e else rel s t
  | _ => rel s t

partial def rels (ss ts : List S) : R Unit := do for (s, t) in ss.zip ts do rel s t

partial def under (xs : List String) (r : R α) : R α := withReader (fun c => { c with vars := xs ++ c.vars, clos := c.clos.filter fun x => !xs.contains x.1 }) r

/-- Is `t` of the text what `s` of the source says? Both in the form of `canon`. -/
partial def rel (s t : S) : R Unit := do
  let c ← read
  match s, t with
  | .a x _, .a y _ => if !(← sameWord x y) then bad s t
  | .a x _, .l (.a y _ :: rs) _ =>
    -- a type with the regions it leaves out
    let some d := c.src.all.get? x | bad s t
    if d.head = "deftype" && x = y && rs.length = rgns d && rs.all (·.kids.isEmpty) then return else bad s t
  | .l [.a h _, e] _, .a v _ =>
    -- `(T f)`, where `f` takes nothing: the variant alone
    if ((c.src.all.get? h).map isCloTy).getD false then closureOf h e v [] s t else bad s t
  | .l (.a h _ :: xs) _, .l (th :: ys) _ =>
    let e := xs.getD 0 default
    -- names that the form gives
    match h, th.word with
    | "let", "let" => match xs, ys with
      | [x, e, b], [y, f, d] => do relVal e f; under [x.word] do rel x y; rel b d
      | _, _ => bad s t
    | "loop", "loop" => do
      let vs := e.kids.map pname
      let us := (ys.getD 0 default).kids
      if us.length ≠ vs.length || xs.length ≠ ys.length then bad s t
      for (a, b) in e.kids.zip us do relVal (pty a) (pty b)
      under vs do
        for (a, b) in e.kids.zip us do rel (a.kids.getD 0 default) (b.kids.getD 0 default)
        rels (xs.drop 1) (ys.drop 1)
    | "region", "region" => if xs.length ≠ ys.length then bad s t else under [e.word] (rels xs ys)
    | "borrow", "borrow" | "borrow!", "borrow!" | "obtain", "obtain" => do
      if xs.length ≠ ys.length then bad s t
      rel e (ys.getD 0 default); under (patNames (xs.getD 1 default)) (rels (xs.drop 1) (ys.drop 1))
    | "slice", "slice" => do if xs.length ≠ ys.length then bad s t else rels (xs.take 3) (ys.take 3); under [(xs.getD 3 default).word] (rels (xs.drop 3) (ys.drop 3))
    | "slice-as", "slice-as" => do if xs.length ≠ ys.length then bad s t else rels (xs.take 4) (ys.take 4); under [(xs.getD 4 default).word] (rels (xs.drop 4) (ys.drop 4))
    | "slice2", "slice2" => do
      if xs.length ≠ ys.length then bad s t
      rels (xs.take 3 ++ (xs.drop 4).take 2) (ys.take 3 ++ (ys.drop 4).take 2)
      under [(xs.getD 3 default).word, (xs.getD 6 default).word] (rels (xs.drop 7) (ys.drop 7))
    | "split", "split" => do if xs.length ≠ ys.length then bad s t else rels (xs.take 2) (ys.take 2); under [(xs.getD 2 default).word, (xs.getD 3 default).word] (rels (xs.drop 2) (ys.drop 2))
    | "match", "match" => do
      if xs.length ≠ ys.length then bad s t
      rel e (ys.getD 0 default)
      for (a, b) in (xs.drop 1).zip (ys.drop 1) do
        if a.kids.length ≠ b.kids.length then bad a b
        under (patNames (a.kids.getD 0 default)) (rels a.kids b.kids)
    | "try", "try" => do
      if xs.length ≠ ys.length then bad s t
      rel e (ys.getD 0 default)
      for (a, b) in (xs.drop 1).zip (ys.drop 1) do
        if a.kids.length ≠ b.kids.length || a.head ≠ "catch" || b.head ≠ "catch" then bad a b
        under [pname (a.kids.getD 1 default)] (rels a.kids b.kids)
    | "forall", "forall" | "exists", "exists" => if xs.length ≠ ys.length then bad s t else under (e.kids.map pname) (rels xs ys)
    | "&", "&" | "&!", "&!" =>
      if xs.length = 1 && ys.length = 2 then rel e (ys.getD 1 default) else if xs.length = ys.length then rels xs ys else bad s t
    | ".", "." => match xs, ys with | [x, .a f _], [y, .a g _] => if f = g then rel x y else bad s t | _, _ => bad s t
    | _, _ =>
    -- a parameter that is a closure
    if let some k := c.clos.lookup h then
      if th.word ≠ k.f || ys.length ≠ k.taken.length + xs.length || (ys.take k.taken.length).map S.word ≠ k.taken then bad s t "a call of a closure"
      return ← rels xs (ys.drop k.taken.length)
    -- a variable that holds one of a type of closures
    if c.vars.contains h && !c.src.all.contains h || c.vars.contains h && th.word.endsWith "%do" then
      if th.word.endsWith "%do" then return ← does (.a h 0) xs th.word ys s t
      if ys.length ≠ xs.length then bad s t
      return ← rels (.a h 0 :: xs) (th :: ys)
    match c.src.all.get? h with
    | some d =>
      if isCloTy d && xs.length = 1 && th.word ≠ h then
        -- `(T f)`: the variant, with what `f` takes
        return ← closureOf h e th.word (ys.map S.word) s t
      if d.head = "defn" && (ins d).any (isFnTy ∘ pty) then return ← copyOf h d xs t
      -- `(f r x)`: `((rgn f r) x)`
      match th with
      | .l (.a "rgn" _ :: f :: rs) _ =>
        -- a region that is not said is `_`
        let n := xs.length - ys.length
        if f.word = h && ys.length ≤ xs.length && n ≤ rs.length && (rs.drop n).all (·.word = "_") then rels (xs.take n) rs; rels (xs.drop n) ys else bad s t
      | _ => plain s t
    | none => plain s t
  | .l (h@(.l ..) :: xs) _, .l (.a f _ :: ys) _ =>
    if f.endsWith "%do" then does h xs f ys s t else bad s t
  | .l xs _, .l ys _ => if xs.length ≠ ys.length then bad s t else rels xs ys
  | _, _ => bad s t

/-- The closure `e` as a value of the type `T`: the variant `v`, with what it takes. -/
partial def closureOf (T : String) (e : S) (v : String) (taken : List String) (s t : S) : R Unit := do
  let c ← read
  if !v.startsWith (T ++ ".c%") then bad s t
  let some do_ := c.txt.get? (T ++ "%do") | bad s t "no function that calls it"
  checkDo T do_
  let some arm := (doArms do_).find? fun a => (a.kids.getD 0 default).head = v || (a.kids.getD 0 default).word = v | bad s t "no arm for the closure"
  closure e (arm.kids.getD 1 default).head taken taken

/-- The same head, the same number of parts; a type may have regions that the source leaves out. -/
partial def plain (s t : S) : R Unit := do
  let xs := s.kids; let ys := t.kids
  if xs.length = ys.length then return ← rels xs ys
  match (← read).src.all.get? s.head with
  | some d => if d.head = "deftype" && xs.length + rgns d = ys.length && (ys.drop xs.length).all (·.kids.isEmpty) then rels xs ys else bad s t
  | none => bad s t

/-- `(h x…)`, `h` of a type `T` of closures, is `(T%do h x…)`; `h` may be a borrow of one. -/
partial def does (h : S) (xs : List S) (f : String) (ys : List S) (s t : S) : R Unit := do
  let c ← read
  let T := (f.dropEnd 3).toString
  let some d := c.src.all.get? T | bad s t
  let some do_ := c.txt.get? f | bad s t
  if !isCloTy d || ys.length ≠ xs.length + 1 then bad s t
  checkDo T do_
  let g := ys.getD 0 default
  (if g.head = "deref" && h.head ≠ "deref" then rel h (g.kids.getD 1 default) else rel h g)
  rels xs (ys.drop 1)

partial def doArms (d : S) : List S := ((bodyOf d).getD 0 default).kids.drop 2

/-- `T%do` calls, for each variant, one function with what the variant holds and then the arguments, in order. -/
partial def checkDo (T : String) (d : S) : R Unit := do
  if (← get).done.contains (T ++ "%do") then return
  modify fun s => { s with done := s.done.insert (T ++ "%do") [] }
  let ps := (ins d).map pname
  let b := (bodyOf d).getD 0 default
  if b.head ≠ "match" || (b.kids.getD 1 default).word ≠ ps.headD "" then bad (w T) b "a type of closures"
  for a in doArms d do
    match a.kids with
    | [.l (v :: hs) _, .l (_ :: as) _] => if !v.word.startsWith (T ++ ".c%") || as.map S.word ≠ hs.map S.word ++ ps.drop 1 || as.any (·.word = "") then bad (w T) a "a type of closures"
    | [.a v _, .l (_ :: as) _] => if !v.startsWith (T ++ ".c%") || as.map S.word ≠ ps.drop 1 then bad (w T) a "a type of closures"
    | [.a v _, _] => if !v.endsWith "%z" then bad (w T) a "a type of closures"
    | _ => bad (w T) a "a type of closures"

/-- The function `f` of the text is the closure `s` that stands here; what it takes from around it are the variables `taken`, which are named `names` where `f` is
called. A function named, or a closure given on, is one that calls it. -/
partial def closure (s : S) (f : String) (taken names : List String) : R Unit := do
  let c ← read
  let some d := c.txt.get? f | bad s (w f) "no function for the closure"
  let ps := ins d
  let k := taken.length
  if (ps.take k).map pname ≠ taken || names.length ≠ k then bad s (w (show_ (at_ ps) ++ " " ++ toString taken)) "what the closure takes"
  if !taken.all fun x => c.vars.contains x || c.clos.any fun y => y.2.taken.contains x then
    -- names that a template made its own are written with the number of the text
    let own ← taken.filterM fun x => do
      let st ← get
      let (a, m) := pieces x
      let back := m.map fun y => st.back.getD y ""
      return !(c.vars.contains x || c.clos.any (fun y => y.2.taken.contains x) || c.vars.contains (String.join ((a.zip ("" :: back)).map fun (p, q) => if q = "" then p else "%" ++ q ++ p)))
    if !own.isEmpty then bad s (w (toString own)) "the closure takes what is no variable"
  let qs := ps.drop k
  let b := (bodyOf d).getD 0 default
  for x in ((field d ":is").map S.kids).getD [] do
    if words.contains (pname x) || c.src.all.contains (pname x) then bad s x "what a name means in a closure"
  if qs.any fun q => taken.contains (pname q) then bad s (w f) "a name twice"
  modify fun st => { st with made := st.made + 1 }
  match s with
  | .l [.a "fn" _, .l us _, e] _ =>
    if us.length ≠ qs.length then bad s (at_ qs) "the parameters of a closure"
    let nm (u : S) := match u with | .a x _ => x | u => pname u
    under (us.map nm) do
      for (u, q) in us.zip qs do
        rel (w (nm u)) (w (pname q))
        match u with | .l [_, t] _ => rel t (pty q) | _ => pure ()
      rel e b
  | _ => under (qs.map pname) (rel (at_ (s :: qs.map (w ∘ pname))) b)

/-- `(f x…)`, where `f` takes closures, is a call of the copy of `f` for them: without them, and at the end what they take. -/
partial def copyOf (h : String) (d : S) (xs : List S) (t : S) : R Unit := do
  let c ← read
  let s := at_ (w h :: xs)
  let (g, rs) := match t.kids.getD 0 default with | .l (.a "rgn" _ :: g :: rs) _ => (g.word, rs) | g => (g.word, [])
  let ys := t.kids.drop 1
  let ps := ins d
  let front := xs.length - ps.length
  if xs.length < ps.length || rs.length < front then bad s t "arguments"
  rels (xs.take front) rs
  let as := xs.drop front
  let some e := c.txt.get? g | bad s t "no copy of the function"
  if !g.contains '%' then bad s t "no copy"
  let own := (ps.filter fun p => !isFnTy (pty p))
  let us := ins e
  let plainArgs := (ps.zip as).filter fun (p, _) => !isFnTy (pty p)
  if us.length ≠ ys.length || us.length < own.length then bad s t "arguments"
  rels (plainArgs.map (·.2)) (ys.take own.length)
  let extra := us.drop own.length |>.zip (ys.drop own.length)
  -- the closures, in order: what the j-th takes stands under `%cj%x`
  let tail := (g.splitOn "%c").getLast?.getD ""
  let mut clos : List (String × Clo) := []
  let mut j := 0
  let mut used := 0
  for (p, a) in ps.zip as do
    if isFnTy (pty p) then
      let pre := s!"%c{j}%"
      let mineOf := extra.filter fun (u, _) => (pname u).startsWith pre
      -- a function of the program, given by its name, is called itself
      let f ← match c.ends.get? s!"{tail}x{j}" with
        | some f => pure f
        | none =>
          let n := a.word
          if n = "" || c.vars.contains n || (c.clos.lookup n).isSome || !mineOf.isEmpty || (c.src.all.get? n).isNone || (c.txt.get? n).isNone then bad s t s!"no function for the closure {j}"
          clos := (pname p, ⟨n, []⟩) :: clos; j := j + 1
          continue
      let names := mineOf.map fun (u, _) => ((pname u).drop pre.length).toString
      let given := mineOf.map fun (_, y) => y.word
      if names ≠ given then bad s t "what a closure takes"
      closure a f given (mineOf.map fun (u, _) => pname u)
      clos := (pname p, ⟨f, mineOf.map fun (u, _) => pname u⟩) :: clos
      used := used + mineOf.length; j := j + 1
  if used ≠ extra.length then bad s t "what the closures take"
  match (← get).done.get? g with
  | some was => if was != clos then bad s t "another closure"
  | none =>
    modify fun st => { st with done := st.done.insert g clos }
    let params := own.map pname
    withReader (fun c => { c with vars := params, clos := clos }) do
      for (p, u) in own.zip us do rel (w (pname p)) (w (pname u)); rel (pty p) (pty u)
      isOk d e
      relBody d e

/-- What the names of types and of regions mean in a function made of a closure: only names that are parameters where it was written. -/
partial def isOk (d e : S) : R Unit := do
  let gs := (((field d ":gen").map S.kids).getD []).map (fun g => match g with | .a x _ => x | g => pname g) ++ (((field d ":rgn").map S.kids).getD []).map S.word
    -- the regions that only the types of the parameters name, and the one a reference has when the source names none
    ++ (ins d).flatMap fun p => (pname p ++ "%") :: Expand.wordsOf (pty p)
  for x in ((field e ":is").map S.kids).getD [] do
    if !gs.contains (pname x) then bad (at_ (gs.map w)) x "what a name means in a copy"

partial def relBody (d e : S) : R Unit := do
  let D ← read
  let ps := (ins d).map pname
  -- the conditions: those written, and the invariants of types
  for k in [":pre", ":post"] do
    let a := ((field d k).map conj).getD []; let b := ((field e k).map conj).getD []
    let out := ((field d ":out").map fun o => [pname o]).getD []
    under out do
      -- the invariants of types stand before or after what is written
      let inv (y : S) := match y with
        | .l [.a f _, .a x _] _ => ps.contains x && ((D.src.all.get? f).map fun g => g.head == "defspec" && ((field g ":inv").map (·.word == "true")).getD false).getD false
        | _ => false
      let said := a.map show_
      let mut rest := b.filter fun y => !inv y || said.contains (show_ y)
      for x in a do match rest with
        | y :: r => rel x y; rest := r
        | [] => bad (w k) (w (toString (b.map show_))) "a condition is missing"
      if !(e.kids.getD 1 default).word.contains '%' then
        for y in rest do bad (w k) y "a condition that was not written"
  match field d ":dec", field e ":dec" with
  | none, none => pure ()
  | some a, some b => rel a b
  | some a, none => bad a (w "()") ":dec"
  | none, some b => bad (w "()") b ":dec"
  rel ((bodyOf d).getD 0 default) ((bodyOf e).getD 0 default)

end

/-- `drop%T` only takes apart and frees. -/
partial def dropFn (s : S) : Bool :=
  match s with
  | .a .. => true
  | .l [] _ => true
  | .l (.a h _ :: xs) _ => match h with
    | "do" | "unbox" | "drop%" | "recur" => xs.all dropFn
    | "match" => (xs.getD 0 default).kids.isEmpty && (xs.drop 1).all fun a => match a.kids with | [_, b] => dropFn b | _ => false
    | "loop" => match xs with | [.l vs _, b] => vs.all (fun v => dropFn (pty v)) && dropFn b | _ => false
    | "let" => match xs with | [_, e, b] => dropFn e && dropFn b | _ => false
    | _ => h.startsWith "drop%" && xs.all dropFn
  | _ => false

def fields (d : S) : List (String × S) :=
  let rec go : List S → List (String × S)
    | .a k _ :: v :: r => if k.startsWith ":" then (k, v) :: go r else go (v :: r)
    | _ :: r => go r
    | [] => []
  go (d.kids.drop 2)

/-- The definition `e` of the text is `d` of the source. -/
def relDef (d e : S) : R Unit := do
  if d.head ≠ e.head then bad d e
  if d.head = "defn" then
    let ps := ins d; let us := ins e
    if ps.length ≠ us.length then bad (at_ ps) (at_ us) "the parameters"
    under (ps.map pname) do
      for (p, u) in ps.zip us do rel (w (pname p)) (w (pname u)); rel (pty p) (pty u)
      let o := (field d ":out").getD default; let q := (field e ":out").getD default
      rel (w (pname o)) (w (pname q)); rel (pty o) (pty q)
      relBody d e
    for (k, v) in fields d do
      if ![":doc", ":in", ":out", ":pre", ":post", ":dec", ":body", ":rgn"].contains k then
        match field e k with
        | none => bad (w k) (w "()") "a field is missing"
        | some u => rel v u
    for r in ((field d ":rgn").map S.kids).getD [] do
      let mut found := false
      for x in ((field e ":rgn").map S.kids).getD [] do
        if !found then found := ← (if r.kids.isEmpty && x.kids.isEmpty then sameWord r.word x.word else return show_ x = show_ r)
      if !found then bad r (w "()") "a region is missing"
    for (k, v) in fields e do
      if ![":doc", ":rgn", ":eff", ":pre", ":post"].contains k && (field d k).isNone then bad (w k) v "a field that was not written"
  else if isCloTy d then
    let some b := field e ":body" | bad d e
    if b.head ≠ "enum" || !(b.kids.drop 1).all fun v => ((if v.word = "" then v.head else v.word).startsWith "c%") then bad d e "a type of closures"
  else
    let a := (fields d).filter (·.1 ≠ ":doc"); let b := (fields e).filter (·.1 ≠ ":doc")
    let vs := (ins d).map pname
    under vs do
      for (k, v) in a do
        match b.lookup k with
        | none => if d.head = "extern" then pure () else bad (w k) (w "()") "a field is missing"
        | some u => rel v u
      for (k, v) in b do if (a.lookup k).isNone && ![":rgn", ":eff"].contains k then bad (w k) v "a field that was not written"

/-- The answer in lines, and whether all is well. -/
def check (files : List (String × List S × List String)) (text : List S) (more : Bool) : List String × Bool := Id.run do
  let src := files.flatMap fun f => f.2.1
  let nameOf (d : S) := (d.kids.getD 1 default).word
  let isDef (d : S) := ["defn", "deftype", "defmacro", "extern", "defspec", "deflemma", "defind"].contains d.head || d.head.startsWith "def"
  -- the macros in the source as written; calls of them between the definitions stand for definitions
  let mut D : Defs := { all := src.foldl (fun m d => if isDef d && !(d.head = "extern" && m.contains (nameOf d)) then m.insert (nameOf d) d else m) {} }
  -- a macro is seen in its module and where that is imported, also through others
  let imports : Std.HashMap String (List String) := files.foldl (fun m f => m.insert f.1 f.2.2) {}
  let mut reach : Std.HashMap String (Std.HashSet String) := {}
  for (n, _, is) in files do
    let mut r : Std.HashSet String := ({} : Std.HashSet String).insert n
    let mut todo := is
    while !todo.isEmpty do
      let i := todo.headD ""; todo := todo.drop 1
      if !r.contains i then r := r.insert i; todo := (imports.get? i).getD [] ++ todo
    reach := reach.insert n r
  let home := files.foldl (fun m f => f.2.1.foldl (fun m d => if isDef d && !m.contains (nameOf d) then m.insert (nameOf d) f.1 else m) m) ({} : Std.HashMap String String)
  D := { D with home, reach }
  let mut st : Expand.St := { next := 1 }
  let mut out : List String := []
  let mut defs : List S := []
  let mut calls := 0
  let mut todo := files.flatMap fun f => f.2.1.map fun d => (f.1, d)
  while !todo.isEmpty do
    let (from_, d) := todo.headD default; todo := todo.drop 1
    D := { D with here := from_ }
    if d.head = "defmacro" then continue
    let (r, st') := ((expand d).run D).run st
    calls := calls + (st'.next - st.next)
    st := { st' with heap := #[], arrs := #[] }
    match r with
    | .error e =>
      let why := match e with | .no w => w | .raised _ => "a raise" | .again _ => "recur"
      out := out ++ [s!"not expanded: {nameOf d}: {why}"]
    | .ok e =>
      if !(Expand.isMacro D d.head && Expand.sees D d.head) then
        if isDef d then defs := e :: defs
      else
        let new := tops (if e.head = "do" then e.kids.drop 1 else [e])
        for n in new do if isDef n then D := { D with all := D.all.insert (nameOf n) n }
        todo := new.map (fun n => (from_, n)) ++ todo
  let ds := (Expand.inlineAll defs.reverse st.next).map canon
  D := { D with all := ds.foldl (fun m d => if d.head = "extern" && ((m.get? (nameOf d)).map (·.head == "defn")).getD false then m else m.insert (nameOf d) d) D.all }
  let txts := (tops text).map canon
  let txt := txts.foldl (fun m d => m.insert (nameOf d) d) ({} : Std.HashMap String S)
  let ends := txts.foldl (fun m d => match (nameOf d).splitOn "%c" with | [_] | [] => m | xs => m.insert (xs.getLast?.getD "") (nameOf d)) ({} : Std.HashMap String String)
  let c : Ctx := { src := D, txt, ends }
  let mut seen : Seen := {}
  let mut good := 0
  let mut all := 0
  let mut added : List String := []
  let mut drops := 0
  let names := ds.foldl (fun (m : Std.HashMap String S) d => if d.head = "extern" && m.contains (nameOf d) then m else m.insert (nameOf d) d) {}
  for e in txts do
    let n := nameOf e
    if Expand.expands e then continue
    match names.get? n with
    | some d =>
      if d.head = "extern" && e.head = "defn" then added := n :: added; continue
      all := all + 1
      let (r, s') := ((relDef d e).run c).run seen
      seen := s'
      match r with
      | .ok _ => good := good + 1
      | .error m => out := out ++ [s!"not as written: {n}: {m}"]
    | none =>
      if n.startsWith "drop%" then
        all := all + 1
        if (bodyOf e).all dropFn then good := good + 1; drops := drops + 1 else out := out ++ [s!"not as written: {n} does more than free"]
      else if n.contains '%' then pure ()
      else if ["file", "io-error"].contains n then added := n :: added
      else out := out ++ [s!"not of the source: {n}"]
  -- the functions made of closures are compared where the closures stand; one that no call led to is of no closure of the source
  for e in txts do
    let n := nameOf e
    if n.contains '%' && !n.startsWith "drop%" && e.head = "defn" && (n.splitOn "%c").length > 1 && !(names.contains n) then
      let tail := (n.splitOn "%c").getLast?.getD ""
      if !tail.contains 'x' && !seen.done.contains n then out := out ++ [s!"a function of no closure of the source: {n}"]
  for (n, d) in names.toList do
    if d.head = "defn" && !txt.contains n && !((ins d).any (isFnTy ∘ pty)) && !Expand.expands d then out := out ++ [s!"not in the text: {n}"]
  if more then for (n, d) in names.toList do if d.head = "defn" && !txt.contains n then out := out ++ [s!"left out, for it takes closures: {n}"]
  out := out ++ (if added.isEmpty then [] else [s!"of the runtime, not of the source: {" ".intercalate added.reverse}"])
  let ok := good = all && !out.any fun l => !(l.startsWith "of the runtime") && !(l.startsWith "left out")
  return (out ++ [s!"as written: {good} of {all} definitions; macros expanded again: {calls}; closures compared: {seen.made}"], ok)

end Ki.Source
