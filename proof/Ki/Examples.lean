import Ki.Sound
/-! Functions of the core with every check left out: which the checker takes and which it must not. -/
namespace Ki.Examples
open Ki

def v (i : Nat) : Atom := .var i
def n (k : Int) : Atom := .lit k
def u64 : IntTy := ⟨63, false⟩
/-- left out, or kept -/
def no : Chk := .left 0
def inU64 (i : Nat) : Cond := within u64 (.val i)
/-- `let` with nothing said of the value -/
def _root_.Ki.Exp.bind' (x body : Exp) : Exp := .bind x .tt body
def lt (a b : Term) : Cond := .le (.add a (.lit 1)) b

/-- sum of a: loop ((i 0) (s 0)) :inv (<= i (len a)); s is added with +% -/
def sum (k : Chk) : Fun where
  arity := 1
  pre := .tt
  post := .tt
  touch := .none
  body := .loop [n 0, n 0] (.and (within u64 (.val 1)) (.le (.val 1) (.len 0))) none
    (.ite (.le (.len 0) (.val 1)) (.atom (v 2))
      (.bind' (.get (some u64) 0 k (v 0) (v 1)) (.bind' (.arith .wadd u64 no (v 2) (v 3)) (.bind' (.arith .add u64 k (v 1) (n 1)) (.recur [v 5, v 4])))))

/-- the same, but it reads the element at (len a) too -/
def sumOff : Fun := { sum no with
  body := .loop [n 0, n 0] (.and (within u64 (.val 1)) (.le (.val 1) (.len 0))) none
    (.ite (lt (.len 0) (.val 1)) (.atom (v 2))
      (.bind' (.get (some u64) 0 no (v 0) (v 1)) (.bind' (.arith .wadd u64 no (v 2) (v 3)) (.bind' (.arith .add u64 no (v 1) (n 1)) (.recur [v 5, v 4]))))) }

/-- (idx a x) :post (< r (len a)), of a not empty: x mod (len a) -/
def idx : Fun where
  arity := 2
  pre := .and (inU64 1) (lt (.lit 0) (.len 0))
  post := .and (inU64 2) (lt (.val 2) (.len 0))
  touch := .none
  body := .bind' (.len (v 0)) (.arith .mod u64 no (v 1) (v 2))

/-- uses idx (function 0) of an array of 16 -/
def useIdx : Fun where
  arity := 2
  pre := .and (inU64 1) (.eq (.len 0) (.lit 16))
  post := .tt
  touch := .none
  body := .bind' (.call no 0 [v 0, v 1]) (.bind' (.arith .mul u64 no (v 2) (n 1152921504606846975)) (.get (some u64) 0 no (v 0) (v 2)))

/-- the same with no :pre: the call is not allowed -/
def useIdxBad : Fun := { useIdx with pre := inU64 1 }

/-- a lie: :post (< r 8) of x -/
def lie : Fun where
  arity := 1
  pre := inU64 0
  post := lt (.val 1) (.lit 8)
  touch := .none
  body := .atom (v 0)

/-- a - b where b <= a on one path only -/
def subIf (c : Cond) : Fun where
  arity := 2
  pre := .and (inU64 0) (inU64 1)
  post := .tt
  touch := .none
  body := .ite c (.arith .sub u64 no (v 0) (v 1)) (.atom (n 0))

#guard checkProg [sum no]
#guard checkProg [idx, useIdx]
#guard checkProg [subIf (.le (.val 1) (.val 0))]
#guard !checkProg [sumOff]
#guard !checkProg [idx, useIdxBad]
#guard !checkProg [lie]
#guard !checkProg [subIf (.le (.val 0) (.val 1))]

/-! Memory. Field 1 and field 2 of a struct, a number each; f1 i: field 1 of the struct at place i. -/

def f1 (i : Nat) : Term := .mem u64 1 (v i) (.lit 0)

/-- c.f1 := c.f1 + 1 if it is below 8, with :pre and :post (<= c.f1 8) -/
def count1 (bound : Int) : Fun where
  arity := 1
  pre := .le (f1 0) (.lit 8)
  post := .le (f1 0) (.lit 8)
  touch := .one 1
  body := .bind' (.load u64 1 (v 0)) (.ite (lt (.val 1) (.lit bound)) (.bind' (.arith .add u64 no (v 1) (n 1)) (.store u64 1 (v 0) (v 2))) .unit)

/-- writes field k of a struct b, then calls count1 on a, which may be the same struct -/
def twoRefs (k : Nat) : Fun where
  arity := 2
  pre := .le (f1 0) (.lit 8)
  post := .tt
  touch := { all := true, ks := 0 }
  body := .bind' (.store u64 k (v 1) (n 100)) (.call no 0 [v 0])

/-- a[i] := 5, and then a[j] is taken for 5 -/
def readBack (i j : Nat) : Fun where
  arity := 3
  pre := .and (.and (inU64 1) (inU64 2)) (.and (lt (.val 1) (.len 0)) (lt (.val 2) (.len 0)))
  post := .eq (.val 3) (.lit 5)
  touch := .one 0
  body := .bind' (.set (some u64) 0 no (v 0) (v i) (n 5)) (.get (some u64) 0 no (v 0) (v j))

#guard checkProg [count1 8]
#guard !checkProg [count1 9]
#guard !checkProg [{ count1 8 with touch := .none }]
#guard checkProg [count1 8, twoRefs 2]
#guard !checkProg [count1 8, twoRefs 1]
#guard checkProg [readBack 1 1]
#guard !checkProg [readBack 1 2]

def show' : Res → String
  | .val (.num x) _ => s!"{x}" | .wrong => "wrong" | .stop => "stop" | .fuel => "fuel" | .stuck => "stuck" | _ => "other"
def mem : Heap := ⟨fun _ _ j => .num (j * j), 1, 0⟩
def W : World := fun _ _ _ => none
#guard show' (eval W [] 100 [.arr 0 5] mem (sum no).body) = "30"
#guard show' (eval W [] 100 [.arr 0 5] mem sumOff.body) = "wrong"
#guard show' (eval W [idx, useIdx] 100 [.arr 0 16, .num 35] mem useIdx.body) = "9"

/-- What the theorem says of the sum: for every array and every memory. -/
theorem sum_safe (l : Nat) (k : Fin (maxLen + 1)) (h : Heap) (steps : Nat) (hc : checkProg [sum no] = true) :
    eval W [sum no] steps [.arr l k] h (sum no).body ≠ .wrong :=
  checked_never_wrong W _ hc _ (by simp) _ h steps rfl rfl

#print axioms checked_never_wrong
#print axioms checked_post
end Ki.Examples
