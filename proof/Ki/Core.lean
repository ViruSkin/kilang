/-!
What a program of the core of Ki does. This file is to be read: the theorems of `Ki.Sound` speak of what is written here.

The core has integers of every width, truths (numbers 0 and 1), arrays, `if`, `let`, `loop` with `:inv`, `recur` and calls with
`:pre` and `:post`. What it does not have is `other`: something of which nothing is known but the type of its value.
Operands are names or numbers written out; a variable is its place in the environment, counted from the first one in scope.
Each operation that Ki checks says whether its check is kept. A kept check that fails stops the program (`stop`); one that was
left out and would have failed is `wrong`: from there on the machine code may do anything.
-/
namespace Ki

/-- A type of integers: the number of its highest bit (63 of u64 and i64), and is that the sign. A truth is of one bit, with no
sign. -/
structure IntTy where
  top : Nat
  signed : Bool
  deriving Repr, DecidableEq, Inhabited, Hashable

def IntTy.bits (t : IntTy) : Nat := t.top + 1

def IntTy.lo (t : IntTy) : Int := if t.signed then -(2 ^ t.top) else 0
def IntTy.hi (t : IntTy) : Int := if t.signed then 2 ^ t.top - 1 else 2 ^ t.bits - 1
def IntTy.has (t : IntTy) (n : Int) : Bool := decide (t.lo ≤ n) && decide (n ≤ t.hi)

/-- The number of the type that has the same low bits as n. -/
def IntTy.wrap (t : IntTy) (n : Int) : Int :=
  if t.signed && decide (2 ^ t.top ≤ n % 2 ^ t.bits) then n % 2 ^ t.bits - 2 ^ t.bits else n % 2 ^ t.bits

/-- The low bits of n as a natural number. -/
def IntTy.low (t : IntTy) (n : Int) : Nat := (n % 2 ^ t.bits).toNat

/-- No array has more elements: there are no more addresses. -/
def maxLen : Nat := 2 ^ 48

/-- A value. A reference to an array knows its length, as in the machine code; `loc` says which array it is, as for `ptr`, a
reference to a struct. `opaque` is a value the core has no word for. -/
inductive Val where
  | num (n : Int)
  | arr (loc : Nat) (len : Fin (maxLen + 1))
  | ptr (loc : Nat)
  | unit
  | opaque (k : Nat)

/-- The memory. What it holds is of kinds: the elements of arrays of one type are of one kind, the fields of one name (of any
struct) are of one kind. `mem k loc i` is element i of the array loc, or (i = 0) the field of the struct loc. `rest` is all the
rest: the other memory, the world outside. -/
structure Heap where
  mem : Nat → Nat → Nat → Val
  next : Nat
  rest : Nat

/-- Kinds of memory: all, or those whose bit is 1 in ks; and `spot = (k, i)`: of the kind k only what lies at the index i. -/
structure Touch where
  all : Bool
  ks : Nat
  spot : Option (Nat × Nat) := none
  deriving Repr, DecidableEq, Inhabited

def Touch.has (w : Touch) (k : Nat) : Bool := w.all || w.ks.testBit k

/-- May it write the index i of the kind k? -/
def Touch.hits (w : Touch) (k i : Nat) : Bool := w.has k || w.spot == some (k, i)

abbrev Env := List Val

/-- What an operand or a condition is looked at in: the variables and the memory. -/
abbrev Sta := Env × Heap

inductive Atom where
  | lit (n : Int)
  | var (i : Nat)
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- add to mod are checked; the others never stop. -/
inductive Op where
  | add | sub | mul | div | mod | wadd | wsub | wmul | band | bor | bxor | shl | shr
  deriving Repr, DecidableEq

/-- A number in a condition: a whole number without bounds. `mem t k a i` is the number of type t that the memory holds: element i
of the array a, or (i = 0) the field of kind k of the struct a refers to. -/
inductive Term where
  | lit (n : Int)
  | val (i : Nat)
  | len (i : Nat)
  | mem (t : IntTy) (k : Nat) (a : Atom) (i : Term)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (k : Int) (a : Term)
  deriving Repr, DecidableEq, Inhabited, Hashable

inductive Cond where
  | tt
  | ff
  | le (a b : Term)
  | and (a b : Cond)
  | or (a b : Cond)
  | not (a : Cond)
  deriving Repr, DecidableEq, Inhabited

/-- A check: it is in the machine code, or it was left out at the place p of the text (p does nothing: it is for reports). -/
inductive Chk where
  | kept
  | left (p : Nat)
  deriving Repr, DecidableEq, Inhabited

def Chk.isKept : Chk → Bool
  | .kept => true
  | .left _ => false

/-- `test c` is 1 if c holds, else 0. `bind x says body`: `says` speaks of the value of x (the place it gets) and does nothing
when the program runs: the checker shows it of x and then relies on it. So with the `inv` of a loop, and with `dec`, its measure (none: it may go
on for ever): numbers that get less with each round, in the order of a dictionary (`Ki.Ends`).
`halt` does not return (an error raised, the end of the program). `other k ty args` is what the core has no word for: ty is the type of its value, if that is a
number, w the kinds of memory it may write. `load` and `store` are of a field of a struct. -/
inductive Exp where
  | atom (a : Atom)
  | unit
  | halt
  | test (c : Cond)
  | arith (op : Op) (t : IntTy) (chk : Chk) (a b : Atom)
  | cast (t : IntTy) (chk : Chk) (a : Atom)
  | wrap (t : IntTy) (a : Atom)
  | len (a : Atom)
  | get (t : Option IntTy) (k : Nat) (chk : Chk) (a i : Atom)
  | set (t : Option IntTy) (k : Nat) (chk : Chk) (a i v : Atom)
  | load (t : IntTy) (k : Nat) (a : Atom)
  | store (t : IntTy) (k : Nat) (a v : Atom)
  | new (k : Nat) (n v : Atom)
  | ite (c : Cond) (a b : Exp)
  | bind (x : Exp) (says : Cond) (body : Exp)
  | loop (inits : List Atom) (inv : Cond) (dec : Option (List Term)) (body : Exp)
  | recur (args : List Atom)
  | call (chk : Chk) (f : Nat) (args : List Atom)
  | other (k : Nat) (w : Touch) (t : Option IntTy) (args : List Atom)
  deriving Repr, Inhabited

/-- `pre` speaks of the parameters (places 0 to arity - 1), `post` of the result too (place arity) and of the
memory after the call. `touch` says what kinds of memory the function may write: the checker shows it. `dec` is its measure, of the parameters: numbers
that are less in each call it makes; none if it may go on for ever. -/
structure Fun where
  arity : Nat
  pre : Cond
  post : Cond
  touch : Touch
  body : Exp
  dec : Option (List Term) := none
  deriving Repr, Inhabited

abbrev Prog := List Fun

/-! ### Conditions -/

def Val.toNum : Val → Int
  | .num n => n
  | _ => 0

def Val.toLen : Val → Int
  | .arr _ n => n.val
  | _ => 0

def Val.toLoc : Val → Nat
  | .arr l _ | .ptr l => l
  | _ => 0

def look (env : Env) (i : Nat) : Val := env[i]?.getD .unit

def Atom.eval (s : Sta) : Atom → Val
  | .lit n => .num n
  | .var i => look s.1 i

def Term.eval (s : Sta) : Term → Int
  | .lit n => n
  | .val i => (look s.1 i).toNum
  | .len i => (look s.1 i).toLen
  | .mem t k a i => t.wrap (s.2.mem k (a.eval s).toLoc (i.eval s).toNat).toNum
  | .add a b => a.eval s + b.eval s
  | .sub a b => a.eval s - b.eval s
  | .mul k a => k * a.eval s

def Cond.eval (s : Sta) : Cond → Bool
  | .tt => true
  | .ff => false
  | .le a b => decide (a.eval s ≤ b.eval s)
  | .and a b => a.eval s && b.eval s
  | .or a b => a.eval s || b.eval s
  | .not a => !a.eval s

/-! ### Operations -/

/-- A shift is by the count modulo the width. -/
def IntTy.count (t : IntTy) (y : Int) : Nat := (y % t.bits).toNat

def Op.run (op : Op) (t : IntTy) (x y : Int) : Int :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x.tdiv y
  | .mod => x.tmod y
  | .wadd => t.wrap (x + y)
  | .wsub => t.wrap (x - y)
  | .wmul => t.wrap (x * y)
  | .band => t.wrap (t.low x &&& t.low y : Nat)
  | .bor => t.wrap (t.low x ||| t.low y : Nat)
  | .bxor => t.wrap (t.low x ^^^ t.low y : Nat)
  | .shl => t.wrap (x * 2 ^ t.count y)
  | .shr => x / 2 ^ t.count y

/-- Division fails by 0, and where the quotient does not fit (the least number by -1). -/
def Op.fails (op : Op) (t : IntTy) (x y : Int) : Bool :=
  match op with
  | .add => !t.has (x + y)
  | .sub => !t.has (x - y)
  | .mul => !t.has (x * y)
  | .div | .mod => decide (y = 0) || !t.has (x.tdiv y)
  | _ => false

/-- A value read where a number of type t is expected. -/
def Val.as (t : Option IntTy) (v : Val) : Val :=
  match t with
  | some t => .num (t.wrap v.toNum)
  | none => v

def Heap.write (h : Heap) (k loc i : Nat) (v : Val) : Heap :=
  { h with mem := fun m l j => if m = k ∧ l = loc ∧ j = i then v else h.mem m l j }

def Heap.make (h : Heap) (k : Nat) (v : Val) : Heap :=
  { h with mem := fun m l j => if m = k ∧ l = h.next then v else h.mem m l j, next := h.next + 1 }

/-- The memory g, but h where w does not let it differ. -/
def Heap.only (h : Heap) (w : Touch) (g : Heap) : Heap :=
  { g with mem := fun k l j => if w.hits k j then g.mem k l j else h.mem k l j }

/-! ### Running -/

/-- How a run ends: a value; `recur`, for the loop around; stopped, by a check that was kept or by something of `other`; a check
that was left out would have failed; the program has no type (kic refuses it before); it was not given the steps to end. -/
inductive Res where
  | val (v : Val) (h : Heap)
  | recur (vs : List Val) (h : Heap)
  | stop
  | wrong
  | stuck
  | fuel

/-- A check failed. -/
def failed (chk : Chk) : Res := if chk.isKept then .stop else .wrong

/-- What `other k` does with the values it is given: any value and any memory, or it does not return. -/
abbrev World := Nat → List Val → Heap → Option (Val × Heap)

mutual
/-- Run an expression; the number bounds the depth of the run. -/
def eval (W : World) (P : Prog) : Nat → Env → Heap → Exp → Res
  | 0, _, _, _ => .fuel
  | f + 1, env, h, e =>
    match e with
    | .atom a => .val (a.eval (env, h)) h
    | .unit => .val .unit h
    | .halt => .stop
    | .test c => .val (.num (if c.eval (env, h) then 1 else 0)) h
    | .arith op t chk a b =>
      match a.eval (env, h), b.eval (env, h) with
      | .num x, .num y => if op.fails t x y then failed chk else .val (.num (op.run t x y)) h
      | _, _ => .stuck
    | .cast t chk a =>
      match a.eval (env, h) with
      | .num x => if t.has x then .val (.num x) h else failed chk
      | _ => .stuck
    | .wrap t a =>
      match a.eval (env, h) with
      | .num x => .val (.num (t.wrap x)) h
      | _ => .stuck
    | .len a =>
      match a.eval (env, h) with
      | .arr _ n => .val (.num n.val) h
      | _ => .stuck
    | .get t k chk a i =>
      match a.eval (env, h), i.eval (env, h) with
      | .arr l n, .num j => if 0 ≤ j ∧ j < n.val then .val ((h.mem k l j.toNat).as t) h else failed chk
      | _, _ => .stuck
    | .set t k chk a i v =>
      match a.eval (env, h), i.eval (env, h) with
      | .arr l n, .num j => if 0 ≤ j ∧ j < n.val then .val .unit (h.write k l j.toNat ((v.eval (env, h)).as t)) else failed chk
      | _, _ => .stuck
    | .load t k a =>
      match a.eval (env, h) with
      | .ptr l => .val ((h.mem k l 0).as t) h
      | _ => .stuck
    | .store t k a v =>
      match a.eval (env, h) with
      | .ptr l => .val .unit (h.write k l 0 ((v.eval (env, h)).as t))
      | _ => .stuck
    | .new k n v =>
      match n.eval (env, h) with
      | .num n => if hn : 0 ≤ n ∧ n ≤ maxLen then .val (.arr h.next ⟨n.toNat, by omega⟩) (h.make k (v.eval (env, h))) else .stop
      | _ => .stuck
    | .ite c a b => if c.eval (env, h) then eval W P f env h a else eval W P f env h b
    | .bind x _ body =>
      match eval W P f env h x with
      | .val v h => eval W P f (env ++ [v]) h body
      | .recur _ _ => .stuck
      | r => r
    | .loop inits _ _ body => evalLoop W P f env h (inits.map (Atom.eval (env, h))) body
    | .recur args => .recur (args.map (Atom.eval (env, h))) h
    | .call chk g args =>
      match P[g]? with
      | none => .stuck
      | some d =>
        if args.length = d.arity then
          if d.pre.eval (args.map (Atom.eval (env, h)), h) then
            match eval W P f (args.map (Atom.eval (env, h))) h d.body with
            | .recur _ _ => .stuck
            | r => r
          else failed chk
        else .stuck
    | .other k w t args =>
      match W k (args.map (Atom.eval (env, h))) h with
      | none => .stop
      | some (v, g) => .val (v.as t) (h.only w g)

/-- The rounds of a loop, from the one whose variables have the values vs. -/
def evalLoop (W : World) (P : Prog) : Nat → Env → Heap → List Val → Exp → Res
  | 0, _, _, _, _ => .fuel
  | f + 1, env, h, vs, body =>
    match eval W P f (env ++ vs) h body with
    | .recur ws h => if ws.length = vs.length then evalLoop W P f env h ws body else .stuck
    | r => r
end

end Ki
