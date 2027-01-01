import Ki.Read
/-!
The expansion of macros, done again: from the source as it is written to the source without macros. What a macro computes is Ki, so here
is the whole of Ki once more, computed on the text (`ev`). It shares nothing with `kic` but SPEC.md, section 7, and is, like `Ki.Read`, on
trust: `Ki.Source` compares what comes out with the text that `kic` made; an expansion that `kic` got wrong is seen unless the same error
was made here.

A name that a template makes its own is `x%N`; the numbers are not those of `kic`, `Ki.Source` pairs them.
-/
namespace Ki.Expand
open Ki.Read

/-! ### Numbers with a point, exactly -/

/-- The bits of the number `±n/d` rounded to the nearest, ties to even: `p` bits of precision, the least exponent `lo`, `w` bits in all. -/
def round (p : Nat) (lo : Int) (w : Nat) (neg : Bool) (n d : Nat) : Nat :=
  let sign := if neg then 2 ^ (w - 1) else 0
  if n = 0 then sign else
  let e0 : Int := (Nat.log2 n : Int) - Nat.log2 d - p
  let at_ (e : Int) : Nat × Nat × Nat := -- the quotient n / (d 2^e), the rest, the divisor
    let (a, b) := if e ≥ 0 then (n, d * 2 ^ e.toNat) else (n * 2 ^ (-e).toNat, d)
    (a / b, a % b, b)
  let e := max e0 lo
  let e := if (at_ e).1 ≥ 2 ^ p then e + 1 else e
  let e := if (at_ e).1 ≥ 2 ^ p then e + 1 else e
  let (q, r, b) := at_ e
  let q := if 2 * r > b || (2 * r = b && q % 2 = 1) then q + 1 else q
  let bits := if q < 2 ^ (p - 1) then q else ((e - lo).toNat + 1) * 2 ^ (p - 1) + (q - 2 ^ (p - 1))
  let inf := (2 ^ (w - p) - 1) * 2 ^ (p - 1)
  sign + min bits inf

def round64 := round 53 (-1074) 64
def round32 := round 24 (-149) 32

/-- What the bits of a number say: none for one that is no number or not finite, else its sign and its size `n/d`. -/
def parts (p : Nat) (lo : Int) (w : Nat) (x : Nat) : Option (Bool × Nat × Nat) :=
  let neg := x / 2 ^ (w - 1) % 2 = 1
  let ex := x / 2 ^ (p - 1) % 2 ^ (w - p)
  let fr := x % 2 ^ (p - 1)
  if ex = 2 ^ (w - p) - 1 then none else
  let m := if ex = 0 then fr else fr + 2 ^ (p - 1)
  let e : Int := lo + (if ex = 0 then 0 else (ex : Int) - 1)
  some (neg, if e ≥ 0 then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat))

def parts64 := parts 53 (-1074) 64
def parts32 := parts 24 (-149) 32

/-- 64 bits to 32 and back; what is no finite number goes as the processor has it. -/
def to32 (x : Nat) : Nat := match parts64 x with
  | some (s, n, d) => round32 s n d
  | none => ((Float.ofBits x.toUInt64).toFloat32.toBits).toNat
def to64 (x : Nat) : Nat := match parts32 x with
  | some (s, n, d) => round64 s n d
  | none => ((Float32.ofBits x.toUInt32).toFloat.toBits).toNat

/-- `a b + c` with one rounding. -/
def fma (is32 : Bool) (a b c : Nat) : Option Nat :=
  let pt := if is32 then parts32 else parts64
  match pt a, pt b, pt c with
  | some (sa, na, da), some (sb, nb, db), some (sc, nc, dc) =>
    let x : Int := (na * nb * dc : Nat) * (if sa != sb then -1 else 1)
    let y : Int := (nc * (da * db) : Nat) * (if sc then -1 else 1)
    let z := x + y
    let neg := if z = 0 then (sa != sb) && sc else decide (z < 0)
    some ((if is32 then round32 else round64) neg z.natAbs (da * db * dc))
  | _, _, _ => none

def digits (cs : List Char) : Option Nat := if cs.isEmpty || !cs.all Char.isDigit then none else some (cs.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)

def hexs (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else cs.foldlM (fun n c =>
    if c.isDigit then some (n * 16 + (c.toNat - 48)) else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 87))
    else if 'A' ≤ c && c ≤ 'F' then some (n * 16 + (c.toNat - 55)) else none) 0

/-- A whole number as it is written, to the base 10 or 16. -/
def wholeOf (w : String) : Option Int :=
  let cs := w.toList
  let (neg, cs) := match cs with | '-' :: r => (true, r) | _ => (false, cs)
  let n := match cs with
    | '0' :: 'x' :: r => hexs r
    | _ => digits cs
  n.map fun n => if neg then -(n : Int) else n

/-- The bits as a `f64` of a number written with a point or an exponent. `Ki.Expand` writes the number itself as `\x02` and the bits. -/
def pointOf (w : String) : Option Nat :=
  match w.toList with
  | '\x02' :: r => digits r
  | cs =>
    let (neg, cs) := match cs with | '-' :: r => (true, r) | _ => (false, cs)
    if !(cs.head?.map Char.isDigit).getD false then none else
    if cs.take 2 = ['0', 'x'] then none else
    let (m, e) := cs.span fun c => c != 'e' && c != 'E'
    let (i, f) := m.span (· != '.')
    if e.isEmpty && f.isEmpty then none else
    let f := f.drop 1
    let ex : Option Int := match e with
      | [] => some 0
      | _ :: '-' :: r => (digits r).map fun n => -(n : Int)
      | _ :: '+' :: r => (digits r).map fun n => (n : Int)
      | _ :: r => (digits r).map fun n => (n : Int)
    match digits (i ++ f), ex with
    | some n, some ex =>
      let ex := ex - f.length
      some (if ex ≥ 0 then round64 neg (n * 10 ^ ex.toNat) 1 else round64 neg n (10 ^ (-ex).toNat))
    | _, _ => none

/-- The bytes that a string literal is. -/
partial def unstr (w : String) : Option (List UInt8) :=
  let rec go : List Char → Option (List UInt8)
    | ['"'] => some []
    | '\\' :: 'u' :: a :: b :: c :: d :: r => do
      let x ← hexs [a, b, c, d]
      match r with
      | '\\' :: 'u' :: a' :: b' :: c' :: d' :: r' =>
        if 0xD800 ≤ x && x < 0xDC00 then
          let y ← hexs [a', b', c', d']
          if 0xDC00 ≤ y && y < 0xE000 then return (Char.ofNat (0x10000 + (x - 0xD800) * 1024 + (y - 0xDC00))).toString.toUTF8.toList ++ (← go r') else none
        else if 0xDC00 ≤ x && x < 0xE000 then none else return (Char.ofNat x).toString.toUTF8.toList ++ (← go r)
      | _ => if 0xD800 ≤ x && x < 0xE000 then none else return (Char.ofNat x).toString.toUTF8.toList ++ (← go r)
    | '\\' :: c :: r => do
      let b ← match c with
        | '"' => some 34 | '\\' => some 92 | '/' => some 47 | 'b' => some 8 | 'f' => some 12 | 'n' => some 10 | 'r' => some 13 | 't' => some 9 | _ => none
      return b :: (← go r)
    | c :: r => do return c.toString.toUTF8.toList ++ (← go r)
    | [] => none
  match w.toList with | '"' :: r => go r | _ => none

/-- The literal that is these bytes; a byte that is no text by itself is kept as it is, for `unstr` reads no other. -/
def str (bs : List UInt8) : Option String := do
  let t ← String.fromUTF8? ⟨bs.toArray⟩
  let hex (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  return "\"" ++ String.join (t.toList.map fun c =>
    if c = '"' || c = '\\' then "\\" ++ c.toString else if c = '\n' then "\\n" else if c = '\t' then "\\t" else if c = '\r' then "\\r"
    else if c.toNat < 32 then "\\u00" ++ (hex (c.toNat / 16)).toString ++ (hex (c.toNat % 16)).toString else c.toString) ++ "\""

/-! ### Values -/

inductive NT where
  /-- written with no type: a whole number, one with a point -/
  | lit | point
  | int (bits : Nat) (signed : Bool) | f32 | f64
  deriving BEq, DecidableEq, Inhabited, Repr

def NT.whole : NT → Bool | .lit | .int .. => true | _ => false

def numTy : S → Option NT
  | .a w _ => match w with
    | "u8" => some (.int 8 false) | "u16" => some (.int 16 false) | "u32" => some (.int 32 false) | "u64" => some (.int 64 false)
    | "i8" => some (.int 8 true) | "i16" => some (.int 16 true) | "i32" => some (.int 32 true) | "i64" => some (.int 64 true)
    | "f32" => some .f32 | "f64" => some .f64 | _ => none
  | _ => none

/-- Variables are places of the heap. -/
abbrev Env := List (String × Nat)

inductive V where
  /-- a whole number itself; of one with a point the bits (written with no type: those of a `f64`) -/
  | num (t : NT) (n : Int)
  | bool (b : Bool) | unit
  /-- a tree; the parameter `(syn expr T)` it was given to, as it is -/
  | tree (s : S) (arg : Option Nat)
  | data (c : String) (fields : Array Nat)
  | ref (c : Nat) | own (c : Nat)
  /-- an array: its number in `St.arrs` -/
  | arr (i : Nat)
  | fn (f : String) | clo (ps body : List S) (env : Env) (fx : Bool)
  | region
  deriving Inhabited

inductive E where
  | raised (v : V) | again (vs : List V) | no (why : String)

structure St where
  heap : Array V := #[]
  arrs : Array (Array Nat) := #[]
  /-- the number of the expansion; the next one -/
  id : Nat := 0
  next : Nat := 0
  /-- what the parameters of the macro being expanded say of their types -/
  want : Array (Option S) := #[]
  deriving Inhabited

/-- The definitions of the program: by name the form `(defn …)`, `(deftype …)`, `(defmacro …)`, `(extern …)`…; of a variant its fields. -/
structure Defs where
  all : Std.HashMap String S := {}
  /-- by the name of a definition its module; by a module those whose macros it sees: itself, those it imports, and those they import -/
  home : Std.HashMap String String := {}
  reach : Std.HashMap String (Std.HashSet String) := {}
  /-- the module of what is being expanded -/
  here : String := ""
  deriving Inhabited

abbrev M := ReaderT Defs (ExceptT E (StateM St))

def no {α} (s : String) : M α := throw (.no s)

def isMacro (D : Defs) (w : String) : Bool := ((D.all.get? w).map (·.head == "defmacro")).getD false

/-- Is the macro `w` seen where we are? -/
def sees (D : Defs) (w : String) : Bool :=
  match D.reach.get? D.here, D.home.get? w with
  | some r, some h => r.contains h
  | _, _ => true

/-- We are in the module of the definition `w`. -/
def inHome (w : String) (D : Defs) : Defs := { D with here := (D.home.get? w).getD D.here }

def field (d : S) (k : String) : Option S := ((d.kids.zip (d.kids.drop 1)).find? fun x => x.1.word = k).map (·.2)

/-- The forms of the body, all after `:body`. -/
def bodyOf (d : S) : List S := (d.kids.dropWhile fun x => x.word != ":body").drop 1

/-- Does the definition work with trees? -/
def expands (d : S) : Bool := d.head = "defmacro" || ((field d ":eff").map fun e => e.kids.any (·.word = "expand")).getD false

/-- The words of the language: a template does not make them its own (SPEC.md, section 7). -/
def words : Std.HashSet String := Std.HashSet.ofList (("let do if cond when else live-at the cast cast% recur new new-arr arr-of map-file set-at box unbox borrow borrow! slice slice-as slice2 split dot par deref set! swap! grow! . get len raise assert admit use unfold intro inst witness obtain forall exists rgn hole match loop region device try quote quasi unq unq* + - * / mod +% -% *% < <= > >= = != and or not bit-and bit-or bit-xor shl shr mmio-load mmio-store i8 i16 i32 i64 u8 u16 u32 u64 f32 f64 bool unit int str oom never tree arr own & &! -> refine heap fs net io clock rand div dyn admit expand dev alloc err mmio defn defspec deflemma extern deftype defmacro slot true false _ static val aff lin struct enum catch @ $").splitOn " ")

/-- Can the word not be the name of a definition? -/
def badName (w : String) : Bool :=
  match w.toList with
  | [] => true
  | c :: r => c = '"' || c = '%' || c = '\x02' || c.isDigit || (c = '-' && (r.head?.map Char.isDigit).getD false) || r.contains '.' || c = '.' || words.contains w

/-- The type `T` of a schema `(syn expr T)`. -/
def schemaTy (s : S) : Option S := match s with | .l [.a "syn" _, .a "expr" _, t] _ => some t | _ => none

def lits : S → Bool := fun s => match s with | .l (.a "syn" _ :: .a "list" _ :: _) _ => true | _ => false

/-- The constructor named by a word: the type, whether it is dotted, its fields (the types; of a struct with their names). -/
def ctor (D : Defs) (w : String) : Option (Bool × List S) :=
  match w.splitOn "." with
  | [t] => match D.all.get? t with
    | some d => match d.head, field d ":body" with
      | "deftype", some (.l (.a "struct" _ :: fs) _) => some (false, fs)
      | _, _ => none
    | none => none
  | [t, c] => match D.all.get? t with
    | some d => match d.head, field d ":body" with
      | "deftype", some (.l (.a "enum" _ :: vs) _) => (vs.findSome? fun v => match v with
          | .a x _ => if x = c then some [] else none
          | .l (.a x _ :: fs) _ => if x = c then some fs else none
          | _ => none).map fun fs => (true, fs)
      | _, _ => none
    | none => none
  | _ => none

def cell (v : V) : M Nat := modifyGet fun s => (s.heap.size, { s with heap := s.heap.push v })
def load (c : Nat) : M V := return (← get).heap[c]!
def poke (c : Nat) (v : V) : M Unit := modify fun s => { s with heap := s.heap.set! c v }
def newArr (cs : Array Nat) : M V := modifyGet fun s => (.arr s.arrs.size, { s with arrs := s.arrs.push cs })

/-- A value that is kept somewhere else too: a struct is copied with its fields. -/
partial def copy (v : V) : M V := do
  match v with
  | .data c fs => return .data c (← fs.mapM fun f => do cell (← copy (← load f)))
  | v => return v

/-- The whole number `n` as one of type `t`. -/
def int (t : NT) (n : Int) (why : String) : M V :=
  match t with
  | .int b true => if -(2 ^ (b - 1) : Int) ≤ n && n < 2 ^ (b - 1) then return .num t n else no why
  | .int b false => if 0 ≤ n && n < 2 ^ b then return .num t n else no why
  | t => if n.natAbs < 2 ^ 64 then return .num t n else no why

def wrap (t : NT) (n : Int) : V :=
  match t with
  | .int b true => let m := n % 2 ^ b; .num t (if m ≥ 2 ^ (b - 1) then m - 2 ^ b else m)
  | .int b false => .num t (n % 2 ^ b)
  | t => .num t n

/-- A number written with no type gets the one that is asked for. -/
def as (v : V) (t : Option NT) : M V := do
  match v, t with
  | .num .lit n, some (.int b s) => int (.int b s) n "a number out of range"
  | .num .lit _, some _ => no "a whole number where one with a point is asked for"
  | .num .point n, some .f64 => return .num .f64 n
  | .num .point n, some .f32 => return .num .f32 (to32 n.toNat)
  | .num .point _, some _ => no "a number with a point where a whole one is asked for"
  | v, _ => return v

def like (v o : V) : M V := do
  match o with
  | .num .lit _ | .num .point _ => return v
  | .num t _ => as v (some t)
  | _ => return v

def cmp (w : String) (lt eq : Bool) : Option Bool := match w with
  | "<" => some lt | "<=" => some (lt || eq) | ">" => some (!lt && !eq) | ">=" => some (!lt) | "=" => some eq | "!=" => some (!eq) | _ => none

def fcmp (w : String) (x y : Float) : Option Bool := match w with
  | "<" => some (x < y) | "<=" => some (x ≤ y) | ">" => some (x > y) | ">=" => some (x ≥ y) | "=" => some (x == y) | "!=" => some (x != y) | _ => none

def f64 (x : Int) : Float := Float.ofBits x.toNat.toUInt64
def f32 (x : Int) : Float32 := Float32.ofBits x.toNat.toUInt32

def op (w : String) (a b : V) : M V := do
  match a, b with
  | .bool x, .bool y => match w with | "=" => return .bool (x = y) | "!=" => return .bool (x ≠ y) | _ => no "two truth values"
  | .unit, .unit => match w with | "=" => return .bool true | "!=" => return .bool false | _ => no "two units"
  | .num .., .num .. =>
    let a ← like a b; let b ← like b a
    match a, b with
    | .num ta x, .num tb y =>
      if ta.whole && tb.whole then
        if let some r := cmp w (x < y) (x = y) then return .bool r
        let stop := "the program would stop here"
        match w with
        | "+" => int ta (x + y) stop
        | "-" => int ta (x - y) stop
        | "*" => int ta (x * y) stop
        | "/" => if y = 0 then no stop else int ta (x.tdiv y) stop
        | "mod" => if y = 0 then no stop else do let _ ← int ta (x.tdiv y) stop; int ta (x.tmod y) stop
        | _ =>
          let .int bits _ := ta | no "a number with no type: write (the T …)"
          let ux := (x % 2 ^ bits).toNat; let uy := (y % 2 ^ bits).toNat
          let by_ := (y % bits).toNat
          match w with
          | "+%" => return wrap ta (x + y) | "-%" => return wrap ta (x - y) | "*%" => return wrap ta (x * y)
          | "bit-and" => return wrap ta (ux &&& uy) | "bit-or" => return wrap ta (ux ||| uy) | "bit-xor" => return wrap ta (ux ^^^ uy)
          | "shl" => return wrap ta (x * 2 ^ by_) | "shr" => return wrap ta (x / 2 ^ by_)
          | _ => no s!"the operation {w}"
      else if ta != tb then no "numbers of two types" else
      if ta = .f32 then
        let p := f32 x; let q := f32 y
        if let some r := fcmp w p.toFloat q.toFloat then return .bool r
        let r ← match w with | "+" => pure (p + q) | "-" => pure (p - q) | "*" => pure (p * q) | "/" => pure (p / q) | _ => no "numbers with a point"
        return .num .f32 r.toBits.toNat
      else
        let p := f64 x; let q := f64 y
        if let some r := fcmp w p q then return .bool r
        if ta = .point then no "two numbers with no type: write (the T …)" else
        let r ← match w with | "+" => pure (p + q) | "-" => pure (p - q) | "*" => pure (p * q) | "/" => pure (p / q) | _ => no "numbers with a point"
        return .num .f64 r.toBits.toNat
    | _, _ => no "two numbers"
  | _, _ => no "two values that no operation takes"

def cast (t : NT) (v : V) (wraps : Bool) : M V := do
  let .num f x := v | no "a cast of what is no number"
  if f.whole then
    match t with
    | .f64 => return .num .f64 (round64 (x < 0) x.natAbs 1)
    | .f32 => return .num .f32 (round32 (x < 0) x.natAbs 1)
    | t => if wraps then return wrap t x else int t x "the program would stop here"
  else
    let bits := x.toNat
    match t with
    | .f64 => return .num .f64 (if f = .f32 then to64 bits else bits)
    | .f32 => return .num .f32 (if f = .f32 then bits else to32 bits)
    | .int b s =>
      let lo : Int := if s then -(2 ^ (b - 1) : Int) else 0
      let hi : Int := if s then 2 ^ (b - 1) - 1 else 2 ^ b - 1
      match (if f = .f32 then parts32 bits else parts64 bits) with
      | some (neg, n, d) => let q : Int := (n / d : Nat); return .num t (max lo (min hi (if neg then -q else q)))
      | none =>
        let y := if f = .f32 then (f32 x).toFloat else f64 x
        return .num t (if y.isNaN then 0 else if y > 0 then hi else lo)
    | _ => no "a cast to no type"

partial def show_ : S → String
  | .a w _ => w
  | .l xs _ => "(" ++ " ".intercalate (xs.map show_) ++ ")"

/-- A value as a piece of a tree. -/
partial def put (v : V) : M S := do
  match v with
  | .tree s _ => return s
  | .num t n => match t with
    | .lit | .int .. => return .a (toString n) 0
    | .f32 => return .a ("\x02" ++ toString (to64 n.toNat)) 0
    | _ => return .a ("\x02" ++ toString n.toNat) 0
  | .bool b => return .a (if b then "true" else "false") 0
  | .unit => return .l [] 0
  | .arr i =>
    let bs ← ((← get).arrs[i]!).toList.mapM fun c => do
      match ← load c with | .num (.int 8 false) n => pure n.toNat.toUInt8 | _ => no "unq of an array that is no string"
    match str bs with | some w => return .a w 0 | none => no "a string that is no text"
  | _ => no "unq of what is no tree"

/-- `(the T s)` if `v` is an argument of the macro given to a parameter `(syn expr T)`, as it is. -/
def putArg (v : V) : M S := do
  let s ← put v
  match v with
  | .tree _ (some k) => match (← get).want[k]? with
    | some (some t) => return .l [.a "the" 0, t, s] 0
    | _ => return s
  | _ => return s

def mine (D : Defs) (w : String) : Bool := !(w.startsWith ":" || badName w || (D.all.contains w && (!isMacro D w || sees D w)))

def binOps : List String := ["+", "-", "*", "/", "mod", "+%", "-%", "*%", "<", "<=", ">", ">=", "=", "!=", "bit-and", "bit-or", "bit-xor", "shl", "shr"]
def isCmp (w : String) : Bool := ["<", "<=", ">", ">=", "=", "!="].contains w

def treeForms : List String := ["at", "drop", "join", "as-str", "same", "num", "fail", "is-word", "is-name", "is-list", "tree-str", "str-tree"]

def size : NT → Nat | .int b _ => b / 8 | .f32 => 4 | _ => 8

mutual

/-- The template `s`, its holes filled. -/
partial def tmpl (env : Env) (fx : Bool) (s : S) : M S := do
  match s with
  | .a w p => do let D ← read; let st ← get; return if mine D w then .a s!"{w}%{st.id}" p else s
  | .l [.a "unq" _, e] _ => putArg (← ev env fx none e)
  | .l [.a "." d, x, f@(.l (.a "unq" _ :: _) _)] p => return .l [.a "." d, ← tmpl env fx x, ← tmpl env fx f] p
  | .l [.a "." d, x, f] p => return .l [.a "." d, ← tmpl env fx x, f] p
  | .l xs p =>
    let ys ← xs.mapM fun x => do
      match x with
      | .l [.a "unq*" _, e] _ => match ← ev env fx none e with
        | .tree (.l ys _) _ => pure ys
        | _ => no "unq* of what is no list"
      | x => pure [← tmpl env fx x]
    return .l ys.flatten p

/-- The forms of a body, in order. -/
partial def body (env : Env) (fx : Bool) (want : Option S) (xs : List S) : M V := do
  match xs with
  | [] => return .unit
  | .l [.a "let" _, .a x _, e] _ :: r =>
    let v ← copy (← ev env fx none e)
    body ((x, ← cell v) :: env) fx want r
  | [e] => evAs env fx want e
  | e :: r => do let _ ← ev env fx none e; body env fx want r

partial def evAs (env : Env) (fx : Bool) (want : Option S) (e : S) : M V := do
  let v ← ev env fx want e
  match want with | some t => as v (numTy t) | none => return v

partial def slots (env : Env) (v : V) : M (Array Nat) := do
  match v with
  | .arr i => return (← get).arrs[i]!
  | .ref c | .own c => slots env (← load c)
  | _ => no "no array"

/-- The place a reference or an owner leads to. -/
partial def place (v : V) : M Nat := do
  match v with
  | .ref c => match ← load c with
    | .ref d => place (.ref d)
    | _ => return c
  | .own c => return c
  | _ => no "no reference"

/-- The struct or variant behind `v`. -/
partial def record (v : V) : M (String × Array Nat) := do
  match v with
  | .data c fs => return (c, fs)
  | .ref c | .own c => record (← load c)
  | _ => no "no struct"

/-- Do the names of the pattern get values? A value behind a reference gives references to its parts. -/
partial def pat (env : Env) (p : S) (v : V) : M (Option Env) := do
  let D ← read
  match p with
  | .a "_" _ => return some env
  | .a w _ =>
    let lit : Option V := if w = "true" then some (.bool true) else if w = "false" then some (.bool false) else (wholeOf w).map (.num .lit)
    if let some l := lit then
      let rec base (v : V) : M V := do match v with | .ref c | .own c => base (← load c) | v => return v
      match ← op "=" (← base v) l with | .bool true => return some env | _ => return none
    match ctor D w with
    | some (true, []) => if (← record v).1 = w then return some env else return none
    | _ => return some ((w, ← cell v) :: env)
  | .l (.a w _ :: ps) _ =>
    let some _ := ctor D w | no s!"the pattern {w}"
    let (c, fs) ← record v
    if c ≠ w then return none
    if fs.size ≠ ps.length then no "a pattern of another shape"
    let whole := match v with | .data .. => true | _ => false
    let mut env := env
    for (q, f) in ps.zip fs.toList do
      let some e ← pat env q (← if whole then load f else pure (.ref f)) | return none
      env := e
    return some env
  | _ => no "a pattern"

partial def call (f : V) (vs : List V) : M V := do
  match f with
  | .ref c => call (← load c) vs
  | .fn n =>
    let some d := (← read).all.get? n | no s!"the function {n}"
    if d.head ≠ "defn" && d.head ≠ "defmacro" then no s!"{n} is no function with a body"
    let ps := ((field d ":in").map S.kids).getD []
    if ps.length ≠ vs.length then no s!"the arguments of {n}"
    let mut env : Env := []
    for (p, v) in ps.zip vs do
      let v ← as v ((p.kids[1]?).bind numTy)
      env := ((p.kids.headD default).word, ← cell v) :: env
    withReader (inHome n) <| body env (expands d) ((field d ":out").bind fun o => o.kids[1]?) (bodyOf d)
  | .clo ps b env fx =>
    if ps.length ≠ vs.length then no "the arguments of a closure"
    let mut env := env
    for (p, v) in ps.zip vs do
      let (x, t) := match p with | .l [.a x _, t] _ => (x, some t) | .a x _ => (x, none) | _ => ("", none)
      let v ← as v (t.bind numTy)
      env := (x, ← cell v) :: env
    body env fx none b
  | _ => no "a call of what is no function"

/-- Arguments: `ts` the types that the parameters say. -/
partial def args (env : Env) (fx : Bool) (ts : List (Option S)) (es : List S) : M (List V) := do
  let mut vs := []
  for (e, i) in es.zipIdx do
    let v ← evAs env fx (ts[i]?.join) e
    vs := (← copy v) :: vs
  return vs.reverse

/-- A call of the definition `n`; the arguments that it has no parameters for, the first ones, are regions. -/
partial def callDef (env : Env) (fx : Bool) (n : String) (d : S) (es : List S) : M V := do
  let ps := ((field d ":in").map S.kids).getD []
  if es.length < ps.length then no s!"the arguments of {n}"
  call (.fn n) (← args env fx (ps.map fun p => if d.head = "defmacro" then none else p.kids[1]?) (es.drop (es.length - ps.length)))

/-- The expansion of a call of the macro `d`, one step. -/
partial def expand1 (d : S) (es : List S) : M S := do
  let ps := ((field d ":in").map S.kids).getD []
  let many := match ps.getLast? with | some p => ((p.kids[1]?).map lits).getD false | none => false
  let n := ps.length
  if (if many then es.length + 1 < n else es.length ≠ n) then no "the arguments of a macro"
  let was ← get
  let as_ : List V := (List.range n).map fun i => if many && i + 1 = n then .tree (.l (es.drop i) 0) none else .tree es[i]! (some i)
  let want := (ps.map fun p => (p.kids[1]?).bind schemaTy).toArray
  set { was with id := was.next, next := was.next + 1, want := want }
  let v ← call (.fn ((d.kids.getD 1 default).word)) as_
  let r ← putArg v
  let r := match (field d ":out").bind schemaTy with | some t => .l [.a "the" 0, t, r] 0 | none => r
  modify fun s => { s with id := was.id, want := was.want }
  return r

partial def ev (env : Env) (fx : Bool) (want : Option S) (s : S) : M V := do
  let D ← read
  match s with
  | .a w _ =>
    if let some b := pointOf w then return ← as (.num .point b) (want.bind numTy)
    if let some n := wholeOf w then
      if n.natAbs ≥ 2 ^ 64 then no "a number out of range"
      return ← as (.num .lit n) (want.bind numTy)
    if w.startsWith "\"" then
      let some bs := unstr w | no "a string"
      return ← newArr (← bs.toArray.mapM fun b => cell (.num (.int 8 false) b.toNat))
    if w = "true" then return .bool true
    if w = "false" then return .bool false
    if let some c := env.lookup w then return ← load c
    if ((D.all.get? w).map (·.head == "defn")).getD false then return .fn w
    match ctor D w with
    | some (true, []) => return .data w #[]
    | _ => no s!"the name {w}"
  | .l [] _ => return .unit
  | .l (.l (.a "rgn" _ :: f :: _) _ :: es) _ =>
    let some d := D.all.get? f.word | no s!"the function {f.word}"
    callDef env fx f.word d es
  | .l (h@(.l ..) :: es) _ => do let f ← ev env fx none h; call f (← args env fx [] es)
  | .l (.a k _ :: xs) p =>
    let e1 := xs.getD 0 default; let e2 := xs.getD 1 default; let e3 := xs.getD 2 default
    let isTree : V → Bool | .tree .. => true | _ => false
    if binOps.contains k then
      if xs.length ≠ 2 then no k
      let t := if isCmp k then none else want
      let a ← evAs env fx t e1
      op k a (← evAs env fx t e2)
    else match k with
    | "if" => match ← ev env fx none e1 with
      | .bool true => evAs env fx want e2
      | .bool false => body env fx want (xs.drop 2)
      | _ => no "if"
    | "recur" => throw (.again (← args env fx [] xs))
    | "let" => match e1 with
      | .l bs _ =>
        let mut env := env
        for b in bs do env := ((b.kids.getD 0 default).word, ← cell (← copy (← ev env fx none (b.kids.getD 1 default)))) :: env
        body env fx want (xs.drop 1)
      | .a x _ => do let v ← copy (← ev env fx none e2); body ((x, ← cell v) :: env) fx want (xs.drop 2)
    | "do" => body env fx want xs
    | "loop" =>
      let vars := e1.kids.map fun b => (b.kids.getD 0 default).word
      let mut vs : List V := []
      let mut inner := env
      for b in e1.kids do
        let v ← copy (← ev env fx none (b.kids.getD 1 default))
        vs := vs ++ [v]; inner := inner
      let rec skip : List S → List S | .a w p :: v :: r => if w.startsWith ":" then skip r else .a w p :: v :: r | r => r
      let b := skip (xs.drop 1)
      let mut out : Option V := none
      while out.isNone do
        let mut env' := env
        for (x, v) in vars.zip vs do env' := (x, ← cell v) :: env'
        try out := some (← body env' fx want b)
        catch
          | .again new =>
            if new.length ≠ vars.length then no "recur"
            vs ← (new.zip vs).mapM fun (n, o) => like n o
          | e => throw e
      return out.getD .unit
    | "cond" =>
      for a in xs do
        let g := a.kids.getD 0 default
        let c ← if g.word = "else" then pure (V.bool true) else ev env fx none g
        match c with
        | .bool true => return ← body env fx want (a.kids.drop 1)
        | .bool false => pure ()
        | _ => no "cond"
      return .unit
    | "when" => match ← ev env fx none e1 with
      | .bool true => do let _ ← body env fx none (xs.drop 1); return .unit
      | .bool false => return .unit
      | _ => no "when"
    | "and" | "or" =>
      for x in xs do
        match ← ev env fx none x with
        | .bool b => if b != (k == "and") then return .bool b
        | _ => no k
      return .bool (k == "and")
    | "not" => match ← ev env fx none e1 with | .bool b => return .bool (!b) | _ => no k
    | "the" => evAs env fx (some e1) e2
    | "cast" | "cast%" => do
      let v ← ev env fx none e2
      let some t := numTy e1 | no "a cast to what is no number"
      cast t v (k = "cast%")
    | "get" | "set-at" => do
      let a ← ev env fx none e1; let i ← ev env fx none e2
      let v ← if k = "set-at" then ev env fx none e3 else pure .unit
      let cs ← slots env a
      let .num _ i := i | no k
      let some c := cs[i.toNat]? | no "the program would stop here"
      if i < 0 then no "an index below 0"
      if k = "get" then copy (← load c) else do poke c (← copy (← like v (← load c))); return .unit
    | "match" => do
      let v ← ev env fx none e1
      for a in xs.drop 1 do
        if let some env' ← pat env (a.kids.getD 0 default) v then return ← body env' fx want (a.kids.drop 1)
      no "no arm of match"
    | "quasi" => return .tree (← tmpl env fx e1) none
    | "quote" => return .tree e1 none
    | "borrow" | "borrow!" =>
      let b := e2.word
      -- a variable that holds a value is itself the place
      let at_ : Option Nat := match e1 with | .a x _ => env.lookup x | _ => none
      let v ← ev env fx none e1
      let r ← match v, at_ with
        | .ref _, _ | .arr _, _ => pure v
        | .own c, _ => pure (.ref c)
        | _, some c => pure (.ref c)
        | v, none => do pure (.ref (← cell v))
      body ((b, ← cell r) :: env) fx want (xs.drop 2)
    | "deref" => match ← ev env fx none e1 with
      | v@(.arr _) => return v
      | v => do match ← load (← place v) with
        | v => copy v
    | "set!" => do
      let r ← ev env fx none e1; let v ← ev env fx none e2
      let c ← place r
      poke c (← copy (← like v (← load c))); return .unit
    | "swap!" => do
      let r ← ev env fx none e1; let v ← ev env fx none e2
      let c ← place r
      let old ← load c
      poke c (← like v old); return old
    | "." => do
      let (c, fs) ← record (← ev env fx none e1)
      let some (_, ds) := ctor D c | no "a field"
      let some i := ds.findIdx? fun d => (d.kids.getD 0 default).word = e2.word | no s!"the field {e2.word}"
      return .ref fs[i]!
    | "region" => do
      body ((e1.word, ← cell .region) :: env) fx want (xs.drop 1)
    | "new-arr" => do
      let (n, x) := if xs.length = 3 then (e2, e3) else (e1, e2)
      let .num _ n ← ev env fx none n | no k
      let t := want.bind fun t => t.kids.getLast?.bind fun u => match u with | .l [.a "arr" _, u] _ => some u | u => some u
      let v ← evAs env fx (t.filter fun t => (numTy t).isSome) x
      if n < 0 then no k
      newArr (← (Array.replicate n.toNat ()).mapM fun _ => do cell (← copy v))
    | "new" => do return .ref (← cell (← copy (← ev env fx none e2)))
    | "arr-of" => do
      let vs ← (xs.drop 1).toArray.mapM fun x => do cell (← copy (← evAs env fx (some e1) x))
      newArr vs
    | "box" => do
      let t := want.bind fun t => t.kids.getLast?
      let v ← evAs env fx t e1
      if e1.head = "new-arr" then return v else return .own (← cell v)
    | "unbox" => match ← ev env fx none e1 with
      | .own c => load c
      | .arr _ => return .unit
      | _ => no k
    | "grow!" => do
      let a ← ev env fx none e1
      let .num _ n ← ev env fx none e2 | no k
      let v ← ev env fx none e3
      let rec find (v : V) : M Nat := do match v with | .arr i => return i | .ref c | .own c => find (← load c) | _ => no k
      let i ← find a
      let cs := (← get).arrs[i]!
      if n.toNat > cs.size then
        let v ← match cs[0]? with | some c => like v (← load c) | none => pure v
        let new ← (Array.replicate (n.toNat - cs.size) ()).mapM fun _ => do cell (← copy v)
        modify fun s => { s with arrs := s.arrs.set! i (cs ++ new) }
      return match a with | .arr _ => a | _ => .unit
    | "slice" | "slice-as" => do
      let ys := if k = "slice" then xs else xs.drop 1
      let a ← ev env fx none (ys.getD 0 default)
      let .num _ off ← ev env fx none (ys.getD 1 default) | no k
      let .num _ n ← ev env fx none (ys.getD 2 default) | no k
      let b := (ys.getD 3 default).word
      let cs ← slots env a
      let off := off.toNat; let n := n.toNat
      if k = "slice" then
        if off + n > cs.size then no "the program would stop here"
        body ((b, ← cell (← newArr (cs.extract off (off + n)))) :: env) fx want (ys.drop 4)
      else
        let some t := numTy e1 | no k
        let z := size t
        if off + n * z > cs.size then no "the program would stop here"
        let new ← (Array.range n).mapM fun i => do
          let mut x : Nat := 0
          for j in List.range z do
            let .num _ y ← load cs[off + i * z + j]! | no k
            x := x + y.toNat * 256 ^ j
          cell (match t with | .int .. => wrap t x | t => .num t x)
        let r ← body ((b, ← cell (← newArr new)) :: env) fx want (ys.drop 4)
        for i in List.range n do
          let .num _ y ← as (← load new[i]!) (some t) | no k
          let u := (y % 256 ^ z).toNat
          for j in List.range z do poke cs[off + i * z + j]! (.num (.int 8 false) (u / 256 ^ j % 256 : Nat))
        return r
    | "split" => do
      let cs ← slots env (← ev env fx none e1)
      let .num _ n ← ev env fx none e2 | no k
      if n.toNat > cs.size then no "the program would stop here"
      let l ← newArr (cs.extract 0 n.toNat); let r ← newArr (cs.extract n.toNat cs.size)
      body (((xs.getD 3 default).word, ← cell r) :: (e3.word, ← cell l) :: env) fx want (xs.drop 4)
    | "slice2" => do
      let cs ← slots env (← ev env fx none e1)
      let num (j : Nat) : M Nat := do match ← ev env fx none (xs.getD j default) with | .num _ n => return n.toNat | _ => no k
      let i ← num 1; let n ← num 2; let j ← num 4; let m ← num 5
      if i + n > cs.size || j + m > cs.size || j < i + n then no "the program would stop here"
      let z ← match ← load (cs[0]!) with | .num t _ => pure (size t) | _ => no k
      if (j - (i + n)) * z < 8 then no "the program would stop here"
      let x ← newArr (cs.extract i (i + n)); let y ← newArr (cs.extract j (j + m))
      body (((xs.getD 6 default).word, ← cell y) :: (e3.word, ← cell x) :: env) fx want (xs.drop 7)
    | "par" => do let _ ← ev env fx none e1; ev env fx none e2
    | "dot" => do
      let vs ← args env fx [] xs
      let num : V → M Nat | .num _ n => return n.toNat | _ => no k
      let (a, i, b, j, n) ← match vs with
        | [a, b] => do
          let a ← slots env a; let b ← slots env b
          if a.size ≠ b.size then no "the program would stop here"
          pure (a, 0, b, 0, a.size)
        | [a, i, b, j, n] => do pure (← slots env a, ← num i, ← slots env b, ← num j, ← num n)
        | _ => no "dot of blocks"
      if i + n > a.size || j + n > b.size then no "the program would stop here"
      if n = 0 then return .num .point 0
      let val (c : Nat) : M (NT × Int) := do match ← load c with | .num t x => return (t, x) | _ => no k
      let (t, _) ← val a[i]!
      if t = .int 8 true then
        let mut s : Int := 0
        for q in List.range n do s := s + (← val a[i + q]!).2 * (← val b[j + q]!).2
        return ← int (.int 32 true) s "the program would stop here"
      if t ≠ .f32 && t ≠ .f64 then no k
      let ln := if t = .f32 then 4 else 8
      let z := n - n % ln
      let mul (q : Nat) : M V := do op "*" (.num t (← val a[i + q]!).2) (.num t (← val b[j + q]!).2)
      let mut s : Array V := Array.replicate 8 (.num t 0)
      for q in List.range z do s := s.set! (q % ln) (← op "+" s[q % ln]! (← mul q))
      let add (x y : V) := op "+" x y
      let mut r ← if t = .f32 then do add (← add s[0]! s[1]!) (← add s[2]! s[3]!)
        else do add (← add (← add s[0]! s[4]!) (← add s[2]! s[6]!)) (← add (← add s[1]! s[5]!) (← add s[3]! s[7]!))
      for q in List.range (n - z) do r ← add r (← mul (z + q))
      return r
    | "raise" => do throw (.raised (← ev env fx none e1))
    | "try" => do
      try evAs env fx want e1
      catch
        | .raised v =>
          for c in xs.drop 1 do
            let x := (c.kids.getD 1 default).kids
            let t := x.getD 1 default
            let h := match t with | .a w _ => w | t => t.head
            let fits : Bool := match v with
              | .data c _ => (c.splitOn ".").headD "" == h
              | .num .lit _ => ((numTy t).map (·.whole)).getD false
              | .num u _ => numTy t == some u
              | .bool _ => h == "bool" | .unit => h == "unit" | _ => false
            if fits then return ← body (((x.getD 0 default).word, ← cell v) :: env) fx want (c.kids.drop 2)
          throw (.raised v)
        | e => throw e
    | "fn" => return .clo e1.kids (xs.drop 1) env fx
    | "assert" | "use" | "unfold" | "intro" | "inst" | "witness" | "admit" => return .unit
    | "obtain" => body env fx want (xs.drop 2)
    | _ =>
    if k = "len" then
      let v ← ev env fx none e1
      match v with
      | .tree (.l ys _) _ => return .num (.int 64 false) ys.length
      | .tree .. => no "len of a word"
      | v => return .num (.int 64 false) (← slots env v).size
    if k = "drop" && xs.length = 1 then do let _ ← ev env fx none e1; return .unit
    if fx && treeForms.contains k && (env.lookup k).isNone then
      if k = "fail" then no ("fail: " ++ show_ e1)
      let v ← ev env fx none e1
      if k = "str-tree" then
        let bs ← (← slots env v).toList.mapM fun c => do match ← load c with | .num _ n => pure n.toNat.toUInt8 | _ => no k
        match forms ⟨bs.toArray⟩ with | [t] => return .tree t none | _ => no k
      if let .tree t _ := v then
        let ys := t.kids
        let isL := match t with | .l .. => true | _ => false
        match k with
        | "is-list" => return .bool isL
        | "is-name" => return .bool (!isL && !t.word.startsWith ":" && !badName t.word)
        | "is-word" => return .bool (!isL && t.word = e2.word)
        | "num" => match (if isL then none else wholeOf t.word) with
          | some n => if n ≥ 0 && !t.word.startsWith "-" then return .num (.int 64 false) n else no k
          | none => no k
        | "at" | "drop" =>
          if !isL then no k
          let .num _ i ← ev env fx none e2 | no k
          if k = "at" then match ys[i.toNat]? with | some y => return .tree y none | none => no "at past the end"
          else if i.toNat > ys.length then no "drop past the end" else return .tree (.l (ys.drop i.toNat) p) none
        | "tree-str" =>
          let bs ← if t.word.startsWith "\"" then match unstr t.word with | some b => pure b | none => no k else pure (show_ t).toUTF8.toList
          return ← newArr (← bs.toArray.mapM fun b => cell (.num (.int 8 false) b.toNat))
        | "as-str" => match str (show_ t).toUTF8.toList with | some w => return .tree (.a w 0) none | none => no k
        | _ => match ← ev env fx none e2 with
          | .tree u _ => if k = "same" then return .bool (!isL && t.word = u.word && u.word ≠ "") else
              if isL || t.word.startsWith "\"" || u.word = "" || u.word.startsWith "\"" then no k else return .tree (.a (t.word ++ u.word) 0) none
          | _ => no k
      else if k ≠ "at" then no k
    if k = "at" && (env.lookup k).isNone && (!D.all.contains "at") then
      let cs ← slots env (← ev env fx none e1)
      let .num _ i ← ev env fx none e2 | no k
      match cs[i.toNat]? with | some c => return .ref c | none => no "the program would stop here"
    if let some c := env.lookup k then
      let f ← load c
      let rec ps (v : V) : M (List (Option S)) := do match v with
        | .ref c => ps (← load c)
        | .fn n => return (((D.all.get? n).bind (field · ":in")).map fun i => i.kids.map fun p => p.kids[1]?).getD []
        | _ => return []
      return ← call f (← args env fx (← ps f) xs)
    if let some d := D.all.get? k then
      if d.head = "defmacro" then
        if fx then return ← callDef env fx k d xs
        return ← evAs env fx want (← expand1 d xs)
      if d.head = "defn" then return ← callDef env fx k d xs
    if let some (dotted, fs) := ctor D k then
      if fs.length ≠ xs.length then no s!"the fields of {k}"
      let vs ← args env fx (fs.map fun f => if dotted then some f else f.kids[1]?) xs
      return .data k (← vs.toArray.mapM cell)
    -- a type of closures: the closure itself
    if ((D.all.get? k).map (·.head == "deftype")).getD false then return ← ev env fx none e1
    let some t := (match k with
      | "f64-bits" | "f64-sqrt" | "f64-fma" => some NT.f64 | "f32-bits" | "f32-sqrt" | "f32-fma" => some .f32
      | "bits-f64" => some (.int 64 false) | "bits-f32" => some (.int 32 false) | _ => none) | no s!"what is not computed: {k}"
    let vs ← (← args env fx [] xs).mapM fun v => as v (some t)
    let ns ← vs.mapM fun v => match v with | .num u n => if u = t then pure n.toNat else no k | _ => no k
    match k, ns with
    | "f64-bits", [x] => return .num (.int 64 false) (x : Nat)
    | "f32-bits", [x] => return .num (.int 32 false) (x : Nat)
    | "bits-f64", [x] => return .num .f64 (x : Nat)
    | "bits-f32", [x] => return .num .f32 (x : Nat)
    | "f64-sqrt", [x] => return .num .f64 (f64 x).sqrt.toBits.toNat
    | "f32-sqrt", [x] => return .num .f32 (f32 x).sqrt.toBits.toNat
    | "f64-fma", [x, y, z] => match fma false x y z with | some r => return .num .f64 r | none => return .num .f64 (f64 x * f64 y + f64 z).toBits.toNat
    | "f32-fma", [x, y, z] => match fma true x y z with | some r => return .num .f32 r | none => return .num .f32 (f32 x * f32 y + f32 z).toBits.toNat
    | _, _ => no k

end


/-! Functions with `:inline true`, written in place of their calls. The rules are those of `inl-may`, `inl-free`, `inl-fits` and `inl-write` in `compiler/kic.ki`. -/

/-- All the words of the tree, strings left out. -/
partial def wordsOf : S → List String
  | .a w _ => if w.startsWith "\"" then [] else [w]
  | .l xs _ => xs.flatMap wordsOf

def inlined (d : S) : Bool := d.head = "defn" && (field d ":inline").isSome

/-- The first word of a form: itself, or that of the list. -/
def first (s : S) : List String := match s with
  | .a w _ => if w.startsWith "\"" then [] else [w]
  | .l (.a w _ :: _) _ => if w.startsWith "\"" then [] else [w]
  | _ => []
/-- Every word that stands where the form binds a name, wherever: by `let`, `loop`, `fn`, a borrow, a slice, a pattern, `catch`, a parameter. -/
partial def binders : S → List String
  | .a .. => []
  | .l xs p =>
    let here : List String := match (S.l xs p).head with
      | "let" | "loop" | "fn" | "forall" | "exists" | "obtain" | "intro" => match (xs.drop 1).head? with
        | some (.l ks _) => ks.flatMap first
        | some x => first x
        | none => []
      | "catch" => match (xs.drop 1).head? with
        | some (.l ks _) => (ks.head?.map fun k => match k with | .a .. => first k | _ => []).getD []
        | some x => first x
        | none => []
      | "borrow" | "borrow!" | "slice" | "slice-as" | "slice2" | "split" => (xs.drop 1).flatMap fun x => match x with | .a .. => first x | _ => []
      | "match" => (xs.drop 2).flatMap fun x => match x with
        | .l (p@(.a ..) :: _) _ => first p
        | .l (.l ps _ :: _) _ => (ps.drop 1).flatMap wordsOf
        | _ => []
      | _ => []
    let ins := (xs.zip (xs.drop 1)).flatMap fun (k, v) => if k.word = ":in" then v.kids.flatMap first else []
    here ++ ins ++ xs.flatMap binders
/-- The names the form binds. -/
def binds (s : S) : List String := (binders s).filter fun w => !badName w
/-- The names of the definitions in the form. -/
partial def names : S → List String
  | .a .. => []
  | .l xs p =>
    (match (S.l xs p).head with
      | "defn" | "deftype" | "extern" | "defspec" | "deflemma" | "defind" => ((xs.drop 1).head?.map first).getD []
      | _ => []) ++ xs.flatMap names

/-- The words of a form, keywords and the names of fields in `(. x f)` left out. -/
partial def uses : S → List String
  | .a w _ => if w.startsWith "\"" || w.startsWith ":" then [] else [w]
  | .l [.a "." _, x, .a ..] _ => uses x
  | .l xs _ => xs.flatMap uses

/-- The words of the body of `d` that it does not bind, and its name: at a place where one of them is a variable a call stays. -/
def frees (d : S) : List String :=
  let own := Std.HashSet.ofList (binds d)
  ((d.kids[1]?).getD default).word :: ((bodyOf d).flatMap uses).filter fun w => !own.contains w

/-- May the calls of `d` be written in place? `later`: the functions with `:inline true` that lead back to such a one; `vars`: the names that the bodies of such functions bind, `defs`: of the program's definitions. -/
def inlMay (vars defs : Std.HashSet String) (later : List String) (d : S) : Bool := Id.run do
  let some (.l ins _) := field d ":in" | return false
  let some out@(.l ..) := field d ":out" | return false
  let body := bodyOf d
  if (field d ":inline").map (·.word) ≠ some "true" || body.isEmpty || expands d then return false
  if [":gen", ":pre", ":post", ":dec", ":tag", ":univ"].any fun k => (field d k).isSome then return false
  if (body.headD default).head.startsWith "%" then return false
  if (wordsOf out).any fun w => w = "&" || w = "&!" || w = "fn" then return false
  if vars.contains (((d.kids[1]?).getD default).word) then return false
  let params := ins.flatMap first
  let regions := ((field d ":rgn").map fun r => r.kids.flatMap first).getD []
  let own := Std.HashSet.ofList (binds d)
  let free := (body.flatMap uses).all fun w =>
    w ≠ "region" && w ≠ "device" && !regions.contains w && (params.contains w ||
      (!later.contains w && !(if own.contains w then defs.contains w else vars.contains w)))
  return free && params.all (fun p => !defs.contains p && !p.contains '%') && ins.all fun p => match p with
    | .l (_ :: t@(.l ..) :: _) _ => t.head = "&" || t.head = "&!"
    | .l (_ :: .a t _ :: _) _ => !t.startsWith "\""
    | _ => false
/-- The variable that `a` is or is a part of. -/
partial def baseOf : S → Option String
  | .a w _ => if w.startsWith "\"" || badName w || w.startsWith ":" then none else some w
  | .l [.a "." _, x, _] _ => baseOf x
  | _ => none
/-- The same with that variable named `v`. -/
partial def onBase (v : String) : S → S
  | .a _ p => .a v p
  | .l (.a "." d :: x :: r) p => .l (.a "." d :: onBase v x :: r) p
  | s => s
partial def ownNames (ps : List String) (id : Nat) : S → S
  | .a w p => if ps.contains w then .a s!"{w}%{id}" p else .a w p
  | .l [.a "." d, x, f@(.a ..)] p => .l [.a "." d, ownNames ps id x, f] p
  | .l xs p => .l (xs.map (ownNames ps id)) p
def isStr : S → Bool | .a w _ => w.startsWith "\"" | _ => false
/-- The call of `d` with the arguments `as` in place, as expansion `id`; none if it stays a call. -/
def inPlace (d : S) (as : List S) (id : Nat) : Option S := do
  let ps := ((field d ":in").map S.kids).getD []
  if ps.length ≠ as.length then none
  let name (p : S) := (p.kids.headD default).word
  let ty (p : S) := p.kids.getD 1 default
  let brw (p : S) := !(ty p).kids.isEmpty
  let xs := ps.zip as
  let refs := xs.filter fun (p, a) => brw p && !isStr a
  if refs.any fun (_, a) => (baseOf a).isNone then none
  let vs := refs.map fun (p, a) => ((baseOf a).getD "", (ty p).head = "&!")
  if vs.zipIdx.any fun ((v, u), i) => (vs.take i).any fun (w, t) => v = w && (u || t) then none
  let w (s : String) : S := .a s 0
  let l (xs : List S) : S := .l xs 0
  let nums := ["u64", "u32", "u16", "u8", "i64", "i32", "i16", "i8", "f64", "f32", "bool"]
  let own (p : S) := w s!"{name p}%{id}"
  let ys := (bodyOf d).map (ownNames (ps.map name) id)
  let b := match ys with | [y] => y | ys => l (w "do" :: ys)
  let rt := ((field d ":out").map (·.kids.getD 1 default)).getD default
  let b := if nums.contains rt.word then l [w "the", rt, b] else b
  let b := (xs.filter fun (p, _) => brw p).foldr (fun (p, a) b =>
    if isStr a then l [w "let", l [l [own p, a]], b] else
    let h := w (if (ty p).head = "&!" then "borrow!" else "borrow")
    match a with
    | .a .. => l [h, a, own p, b]
    | _ => let v := s!"{name p}%{id}v"; l [h, w ((baseOf a).getD ""), w v, l [w "let", l [l [own p, onBase v a]], b]]) b
  return (xs.filter fun (p, _) => !brw p).foldr (fun (p, a) b => l [w "let", l [l [own p, if nums.contains (ty p).word then l [w "the", ty p, a] else a]], b]) b

/-- The tree with every call of a macro in it replaced by its expansion, and that expanded again. A function over trees is data. -/
partial def expand (s : S) : M S := do
  match s with
  | .l (.a w q :: xs) p =>
    match (← read).all.get? w with
    | some d => if d.head = "defmacro" && sees (← read) w then return ← expand (← expand1 d xs)
    | none => pure ()
    if w = "defn" && expands s then return s
    return .l (.a w q :: (← xs.mapM expand)) p
  | .l xs p => return .l (← xs.mapM expand) p
  | s => return s

/-- The tree, its macros expanded, with the calls of the functions `m` (each with its `frees`) written in place where `vars`, the names that the definition around binds, has none of these, and those in what is written, where code stands (`code`: not in conditions); `:inline true` is left out. -/
partial def inline (m : Std.HashMap String (S × List String)) (vars : Std.HashSet String) (s : S) (code : Bool := true) : StateM Nat S := do
  match s with
  | .l (.a w q :: xs) p =>
    if w = "defn" && expands s then return s
    let code := code && !["assert", "admit", "use", "defspec", "deflemma", "defind", "deftype", "extern"].contains w
    let mut ys := []
    let mut cond := false
    let mut skip := false
    for x in xs do
      if skip then skip := false; continue
      if w = "defn" && x.word = ":inline" then skip := true; continue
      ys := (← inline m vars x (code && !cond)) :: ys
      cond := x.word.startsWith ":" && x.word ≠ ":body"
    ys := ys.reverse
    if code then if let some (d, fs) := m.get? w then if !fs.any vars.contains then
      let id ← get
      if let some t := inPlace d ys id then
        set (id + 1)
        return ← inline m vars t
    return .l (.a w q :: ys) p
  | .l xs p => return .l (← xs.mapM fun x => inline m vars x code) p
  | s => return s

/-- The definitions of the program, macros expanded, with the calls of its functions with `:inline true` written in place. -/
def inlineAll (ds : List S) (id : Nat) : List S :=
  let inl := ds.filter inlined
  if inl.isEmpty then ds else
  let name (d : S) := ((d.kids[1]?).getD default).word
  let vars := Std.HashSet.ofList (inl.flatMap fun d => (bodyOf d).flatMap binds)
  let defs := Std.HashSet.ofList (ds.flatMap names)
  -- the functions that lead, by functions with `:inline true`, to no circle: round by round
  let all := Std.HashSet.ofList (inl.map name)
  let deps := inl.map fun d =>
    let ps := (((field d ":in").map S.kids).getD []).flatMap first
    (name d, ((bodyOf d).flatMap uses).filter fun w => all.contains w && !ps.contains w)
  let later := (inl.foldl (fun left _ =>
    let names := Std.HashSet.ofList (left.map (·.1))
    left.filter fun (_, ws) => ws.any names.contains) deps).map (·.1)
  let m := inl.foldl (fun m d => if !later.contains (name d) && inlMay vars defs later d then m.insert (name d) (d, frees d) else m) {}
  ((ds.mapM fun d => inline m (Std.HashSet.ofList (binds d)) d).run id).1

end Ki.Expand
