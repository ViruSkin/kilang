import Ki.Core
import Ki.Code.X86
/-!
What a program of Ki does, told in words of 64 bits and bytes of memory. This file is to be read: `Ki.Code.Checked` says that the machine
code does what is written here. The arithmetic is that of `Ki.Core` (`Op.run`, `Op.fails`): on whole numbers.

A number of a type is held in a word: `t.val w` is the number the word w stands for, `t.word n` the word for n. A reference is its
address: to an array, that of its length (8 bytes), after which its elements lie; to a struct, that of its first field. What takes no
space (`unit`) is no word at all. A truth is a number of one bit; in memory it takes a byte, which the types of Ki keep at 0 or 1.
-/
namespace Ki

def IntTy.val (t : IntTy) (w : Code.W) : Int := t.wrap w.toNat
def IntTy.word (_ : IntTy) (n : Int) : Code.W := BitVec.ofInt 64 n
/-- The word that stands for the same number of type t as w: of w only the low bits count. -/
def IntTy.canon (t : IntTy) (w : Code.W) : Code.W := t.word (t.val w)
def IntTy.bytes (t : IntTy) : Nat := t.top / 8 + 1

end Ki

namespace Ki.Code

inductive Atom where
  | lit (w : W)
  | var (i : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Cmp where
  | lt | le | gt | ge | eq | ne
  deriving Repr, DecidableEq, Inhabited

def Cmp.run (c : Cmp) (x y : Int) : Bool :=
  match c with
  | .lt => decide (x < y) | .le => decide (x ≤ y) | .gt => decide (y < x) | .ge => decide (y ≤ x) | .eq => decide (x = y) | .ne => decide (x ≠ y)

/-- The types of the words of the parameters and of the result. The first parameter is where the memory for values of structs and enums is
free; the result, if it is such a value, takes `grow` bytes there. `raises`: it may end with an error. `heap`: the second parameter is where
the memory of regions is free, and so is the last word of the result; if not, that stays as it was. -/
structure Sig where
  params : List IntTy
  outs : List IntTy
  grow : Nat := 0
  raises : Bool := false
  heap : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `need c a`: a check that a is not 0. `within c a i`: a check that i is less than the length of the array at a. `loop ts inits body`: ts are the types of the
variables of the loop. -/
inductive Exp where
  | ret (as : List Atom)
  | halt
  | arith (op : Op) (t : IntTy) (chk : Chk) (a b : Atom)
  | cast (t u : IntTy) (chk : Chk) (a : Atom)
  | wrap (t u : IntTy) (a : Atom)
  | cmp (c : Cmp) (t : IntTy) (a b : Atom)
  | need (chk : Chk) (a : Atom)
  | within (chk : Chk) (a i : Atom)
  | load (t : IntTy) (a : Atom)
  | store (t : IntTy) (a v : Atom)
  /-- The word at a, which was read before and was v: nothing has changed it since. That is what the source says (the field of a struct whose array nothing in the program
  replaces), and it is not looked at: if it is not so, nothing is said of the program. -/
  | again (a v : Atom)
  | ite (a : Atom) (x y : Exp)
  | bind (x body : Exp)
  | loop (ts : List IntTy) (inits : List Atom) (body : Exp)
  | recur (args : List Atom)
  | call (f : Nat) (args : List Atom)
  /-- A call of the function whose address a is: one that has these types. -/
  | callv (sg : Sig) (a : Atom) (args : List Atom)
  /-- An error: the address e of its two words; the memory for values of structs and enums is free from a on, that of regions from h on. -/
  | raise (e a h : Atom)
  /-- If the body ends with an error, `hand` is what happens then: its last three variables are those of `raise`. -/
  | try (body hand : Exp)
  /-- What the checks of types and effects of kic rule out: nothing is said of it. -/
  | never
  /-- A call of the system (`Mem.sys`) with its number and four words; its value is the answer. -/
  | sys (nr : W) (a b c d : Atom)
  /-- The n bytes from s on go to d on (`Mem.move`). -/
  | move (d s n : Atom)
  /-- Piece k of `pieces`. `dot` gives its sum (`Mem.gives`), a piece that prints tells its bytes (`Mem.asked`); of another nothing is said but that it was run with these words and gave an
  answer. Of the memory after it only what `Mem.after` says. -/
  | piece (k : Nat) (as : List Atom)
  /-- The memory for values of structs and enums has grown: if it is used up, the machine stops here. -/
  | room
  /-- Where the memory of regions ends: the second of the words of the thread. -/
  | heapEnd
  /-- Where the arguments of the program lie, on AArch64. -/
  | args
  /-- The low byte of a goes out to 2, the stream of errors. -/
  | put (a : Atom)
  deriving Repr, Inhabited

/-- `at'`: the addresses by which it is called where a function is a value. -/
structure Fun extends Sig where
  body : Exp
  at' : List Nat := []
  /-- `:slot true`: the word at this address is 0, or the address of the function that has taken its place. -/
  slot : Option W := none
  deriving Repr, Inhabited

inductive Res where
  | val (vs : List W) (m : Mem)
  | recur (vs : List W) (m : Mem)
  | err (e a h : W) (m : Mem)
  | stop
  /-- a check that was left out would have failed, or the program touches the stack of the machine, or it reads a truth that is not 0 or 1, or calls as a function what is none of these types -/
  | wrong
  /-- not a program: a call of nothing, a wrong number of values -/
  | stuck
  | fuel

def look (env : List W) (i : Nat) : W := env[i]?.getD 0
def Atom.eval (env : List W) : Atom → W
  | .lit w => w
  | .var i => look env i

def canons (ts : List IntTy) (ws : List W) : List W := List.zipWith IntTy.canon ts ws

def failed (chk : Chk) : Res := if chk.isKept then .stop else .wrong

/-- What a function comes to whose body comes to r. -/
def Fun.ends (d : Fun) : Res → Res
  | .val ws m => if ws.length = d.outs.length then .val (canons d.outs ws) m else .stuck
  | .recur _ _ => .stuck
  | .err e a h m => if d.raises then .err e a h m else .stuck
  | r => r

/-- What a call of a function runs: its own body, another function of the program that has taken its place, or what nothing is said of (code that is not of
the program, `load-fn`). -/
inductive Place where
  | own
  | of (g : Fun)
  | none

open Classical in
noncomputable def place (k : Stack) (P : List Fun) (d : Fun) (m : Mem) : Place :=
  match d.slot with
  | .none => .own
  | .some c =>
    if k.owns c 8 then .none else if ld m c 8 = 0 then .own else
    match P.find? (·.at'.contains (ld m c 8).toNat) with
    | .none => .none
    | .some g => if g.toSig = d.toSig then .of g else .none

open Classical in
mutual
noncomputable def eval (k : Stack) (P : List Fun) : Nat → List W → Mem → Exp → Res
  | 0, _, _, _ => .fuel
  | f + 1, env, m, e =>
    match e with
    | .ret as => .val (as.map (Atom.eval env)) m
    | .halt => .stop
    | .arith op t chk a b =>
      let x := t.val (a.eval env); let y := t.val (b.eval env)
      if op.fails t x y then failed chk else .val [t.word (op.run t x y)] m
    | .cast t u chk a => let x := t.val (a.eval env); if u.has x then .val [u.word x] m else failed chk
    | .wrap t u a => .val [u.word (u.wrap (t.val (a.eval env)))] m
    | .cmp c t a b => .val [if c.run (t.val (a.eval env)) (t.val (b.eval env)) then 1 else 0] m
    | .need chk a => if a.eval env = 0 then failed chk else .val [] m
    | .within chk a i =>
      let p := a.eval env
      if k.owns p 8 then .wrong else if (i.eval env).toNat < (ld m p 8).toNat then .val [] m else failed chk
    | .load t a =>
      let p := a.eval env
      if k.owns p t.bytes ∨ (t.top = 0 ∧ 2 ≤ (ld m p 1).toNat) then .wrong else .val [t.canon (ld m p t.bytes)] m
    | .again a v =>
      if k.owns (a.eval env) 8 then .wrong else if ld m (a.eval env) 8 = v.eval env then .val [v.eval env] m else .wrong
    | .store t a v =>
      let p := a.eval env
      if k.owns p t.bytes then .wrong else .val [] (st m p t.bytes (v.eval env))
    | .ite a x y => if a.eval env = 0 then eval k P f env m y else eval k P f env m x
    | .bind x body =>
      match eval k P f env m x with
      | .val vs m => eval k P f (env ++ vs) m body
      | .recur _ _ => .stuck
      | r => r
    | .loop ts inits body =>
      if inits.length = ts.length then evalLoop k P f env m ts (canons ts (inits.map (Atom.eval env))) body else .stuck
    | .recur args => .recur (args.map (Atom.eval env)) m
    | .piece n as =>
      let ws := as.map (Atom.eval env)
      if k.calm n m ws = false then .wrong else let m := m.asked n ws; .val [pieceOut n (m.gives n ws)] (m.after n k.lim k.top ws)
    | .sys nr a b c d =>
      -- the bytes that `write` gives, those that `read` and `getdents64` take, those of `fstat`, the pages that `mmap` makes, those that `mremap` moves, the name of a file
      if (nr = 0 ∨ nr = 1 ∨ nr = 217) ∧ k.owns (b.eval env) (c.eval env).toNat ∨ (nr = 9 ∨ nr = 521) ∧ k.owns (a.eval env) (pages (b.eval env)) ∨ nr = 5 ∧ k.owns (b.eval env) 144 ∨
          (nr = 257 ∨ nr = 263) ∧ k.owns (b.eval env) 4096 ∨
          nr = 25 ∧ (k.owns (a.eval env) (pages (b.eval env)) ∨ k.owns (d.eval env) (pages (b.eval env))) then .wrong
      else match m.sys nr (a.eval env) (b.eval env) (c.eval env) (d.eval env) with | none => .stuck | some (w, m) => .val [w] m
    | .move d s n =>
      if k.owns (d.eval env) (n.eval env).toNat ∨ k.owns (s.eval env) (n.eval env).toNat then .wrong
      else .val [] (m.move (n.eval env).toNat (d.eval env) (s.eval env))
    | .room => .val [] m
    | .heapEnd => if k.owns (m.io.thread + 8) 8 then .wrong else .val [ld m (m.io.thread + 8) 8] m
    | .args => .val [m.io.args] m
    | .put a => .val [] (m.told (.write 2 [(a.eval env).setWidth 8]))
    | .never => .wrong
    | .raise e a h => if e.eval env = 0 then .wrong else .err (e.eval env) (a.eval env) (h.eval env) m
    | .try body hand =>
      match eval k P f env m body with
      | .err e a h m => eval k P f (env ++ [e, a, h]) m hand
      | .recur _ _ => .stuck
      | r => r
    | .callv sg a args =>
      match P.find? (·.at'.contains (a.eval env).toNat) with
      | none => .wrong
      | some d =>
        if d.toSig = sg then
          if args.length = sg.params.length then evalFun k P f d (canons sg.params (args.map (Atom.eval env))) m else .stuck
        else .wrong
    | .call g args =>
      match P[g]? with
      | none => .stuck
      | some d => if args.length = d.params.length then evalFun k P f d (canons d.params (args.map (Atom.eval env))) m else .stuck

/-- The rounds of a loop, from the one whose variables have the values vs. -/
noncomputable def evalLoop (k : Stack) (P : List Fun) : Nat → List W → Mem → List IntTy → List W → Exp → Res
  | 0, _, _, _, _, _ => .fuel
  | f + 1, env, m, ts, vs, body =>
    match eval k P f (env ++ vs) m body with
    | .recur ws m => if ws.length = ts.length then evalLoop k P f env m ts (canons ts ws) body else .stuck
    | r => r

noncomputable def evalFun (k : Stack) (P : List Fun) : Nat → Fun → List W → Mem → Res
  | 0, _, _, _ => .fuel
  | f + 1, d, vs, m =>
    match place k P d m with
    | .own => d.ends (eval k P f vs m d.body)
    | .of g => evalFun k P f g vs m
    | .none => .wrong
end

end Ki.Code
