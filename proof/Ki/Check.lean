import Ki.Solve
/-!
The checker. It walks a function once and keeps the facts in force; `needs` is what a check left out must follow from them.
Nothing here is trusted: `Ki.Sound` proves what a yes means.
-/
namespace Ki

def Atom.num : Atom → Term
  | .lit n => .lit n
  | .var i => .val i

def Atom.len : Atom → Term
  | .lit _ => .lit 0
  | .var i => .len i

def Atom.fits (n : Nat) : Atom → Bool
  | .lit _ => true
  | .var i => decide (i < n)

def Term.fits (n : Nat) : Term → Bool
  | .lit _ => true
  | .val i | .len i => decide (i < n)
  | .mem _ _ a i => a.fits n && i.fits n
  | .add a b | .sub a b => a.fits n && b.fits n
  | .mul _ a => a.fits n

def Cond.fits (n : Nat) : Cond → Bool
  | .tt | .ff => true
  | .le a b => a.fits n && b.fits n
  | .and a b | .or a b => a.fits n && b.fits n
  | .not a => a.fits n

/-! Kinds of memory. -/

def Touch.none : Touch := ⟨false, 0, .none⟩
def Touch.every : Touch := ⟨true, 0, .none⟩
def Touch.one (k : Nat) : Touch := ⟨false, 2 ^ k, .none⟩
/-- An element written: at an index that is written out, or anywhere. -/
def Touch.cell (k : Nat) : Atom → Touch
  | .lit i => ⟨false, 0, some (k, i.toNat)⟩
  | _ => .one k
/-- With the whole kind in place of the one index. -/
def Touch.flat (a : Touch) : Touch := match a.spot with
  | some (k, _) => ⟨a.all, a.ks ||| 2 ^ k, .none⟩
  | .none => a
def Touch.join (a b : Touch) : Touch :=
  if a.spot = b.spot then ⟨a.all || b.all, a.ks ||| b.ks, a.spot⟩
  else if b = .none then a else if a = .none then b
  else ⟨a.flat.all || b.flat.all, a.flat.ks ||| b.flat.ks, .none⟩
def Touch.sub (a b : Touch) : Bool := b.all || (!a.flat.all && a.flat.ks ||| b.ks == b.ks)

/-- Does it speak of no memory that w lets change? -/
def Term.clean (w : Touch) : Term → Bool
  | .lit _ | .val _ | .len _ => true
  | .mem _ k _ i => !w.has k && i.clean w && match w.spot with
    | none => true
    | some (m, j) => m != k || match i with | .lit n => n.toNat != j | _ => false
  | .add a b | .sub a b => a.clean w && b.clean w
  | .mul _ a => a.clean w

def Cond.clean (w : Touch) : Cond → Bool
  | .tt | .ff => true
  | .le a b => a.clean w && b.clean w
  | .and a b | .or a b => a.clean w && b.clean w
  | .not a => a.clean w

/-- What kinds of memory e may write. -/
def writes (P : Prog) : Exp → Touch
  | .set _ k _ _ i _ => .cell k i
  | .store _ k _ _ | .new k _ _ => .one k
  | .other _ w _ _ => w
  | .ite _ a b => (writes P a).join (writes P b)
  | .bind x _ b => (writes P x).join (writes P b)
  | .loop _ _ _ b => writes P b
  | .call _ f _ => match P[f]? with | some d => d.touch | none => .every
  | _ => .none

/-- The places from base on stand for args. -/
def Atom.inst (base : Nat) (args : List Atom) : Atom → Atom
  | .lit n => .lit n
  | .var j => if j < base then .var j else (args[j - base]?).getD (.lit 0)

def Term.inst (base : Nat) (args : List Atom) : Term → Term
  | .lit n => .lit n
  | .val j => if j < base then .val j else match args[j - base]? with | some a => a.num | none => .lit 0
  | .len j => if j < base then .len j else match args[j - base]? with | some a => a.len | none => .lit 0
  | .mem t k a i => .mem t k (a.inst base args) (i.inst base args)
  | .add a b => .add (a.inst base args) (b.inst base args)
  | .sub a b => .sub (a.inst base args) (b.inst base args)
  | .mul k a => .mul k (a.inst base args)

def Cond.inst (base : Nat) (args : List Atom) : Cond → Cond
  | .tt => .tt
  | .ff => .ff
  | .le a b => .le (a.inst base args) (b.inst base args)
  | .and a b => .and (a.inst base args) (b.inst base args)
  | .or a b => .or (a.inst base args) (b.inst base args)
  | .not a => .not (a.inst base args)

def Cond.eq (a b : Term) : Cond := .and (.le a b) (.le b a)

def within (t : IntTy) (x : Term) : Cond := .and (.le (.lit t.lo) x) (.le x (.lit t.hi))

/-- A product as a term: known only if one side is written out. -/
def times (a b : Atom) : Option Term :=
  match a, b with
  | .lit k, _ => some (.mul k b.num)
  | _, .lit k => some (.mul k a.num)
  | _, _ => none

/-- What must hold for the operation not to fail. The divisor must be above 0, or below -1 for a signed type. -/
def needs (op : Op) (t : IntTy) (a b : Atom) : Cond :=
  match op with
  | .add => within t (.add a.num b.num)
  | .sub => within t (.sub a.num b.num)
  | .mul => match times a b with | some m => within t m | none => .ff
  | .div | .mod => .and (if t.signed then .or (.le (.lit 1) b.num) (.le b.num (.lit (-2))) else .le (.lit 1) b.num) (within t a.num)
  | _ => .tt

/-- r is m brought into the type t. -/
def wrapped (t : IntTy) (m r : Term) : Cond :=
  .and (within t r) (.and (.or (.not (within t m)) (.eq r m)) (.or (.le m (.lit (-1))) (.le r m)))

def small (t : IntTy) (a : Term) : Cond := .and (.le (.lit 0) a) (.le a (.lit t.hi))

/-- What is known of the result r of an operation that did not fail. -/
def gives (op : Op) (t : IntTy) (a b : Atom) (r : Term) : Cond :=
  match op with
  | .add => .and (within t r) (.eq r (.add a.num b.num))
  | .sub => .and (within t r) (.eq r (.sub a.num b.num))
  | .mul => .and (within t r) (match times a b with | some m => .eq r m | none => .tt)
  | .div => .and (within t r) (match b with
    | .lit d => if 0 < d then .or (.le a.num (.lit (-1))) (.and (.le (.mul d r) a.num) (.le a.num (.add (.mul d r) (.lit (d - 1))))) else .tt
    | _ => .or (.not (.and (.le (.lit 0) a.num) (.le (.lit 0) b.num))) (.and (.le (.lit 0) r) (.le r a.num)))
  | .mod => .and (.or (.le a.num (.lit (-1))) (.and (.le (.lit 0) r) (.le r a.num)))
      (.and (.or (.le (.lit 0) a.num) (.and (.le a.num r) (.le r (.lit 0))))
        (.or (.le b.num (.lit 0)) (.and (.le (.add r (.lit 1)) b.num) (.le (.sub (.lit 1) b.num) r))))
  | .wadd => wrapped t (.add a.num b.num) r
  | .wsub => wrapped t (.sub a.num b.num) r
  | .wmul => match times a b with | some m => wrapped t m r | none => within t r
  | .shl => match b with
    | .lit k => wrapped t (.mul (2 ^ t.count k) a.num) r
    | _ => within t r
  | .shr => match b with
    | .lit k => .and (.le (.mul (2 ^ t.count k) r) a.num) (.le a.num (.add (.mul (2 ^ t.count k) r) (.lit (2 ^ t.count k - 1))))
    | _ => .and (.or (.le a.num (.lit (-1))) (.and (.le (.lit 0) r) (.le r a.num)))
        (.or (.le (.lit 0) a.num) (.and (.le a.num r) (.le r (.lit (-1)))))
  | .band => .and (within t r) (.and (.or (.not (small t a.num)) (.and (.le (.lit 0) r) (.le r a.num)))
      (.or (.not (small t b.num)) (.and (.le (.lit 0) r) (.le r b.num))))
  | .bor | .bxor => .and (within t r) (.or (.not (.and (small t a.num) (small t b.num)))
      (.and (.le (.lit 0) r) (.le r (.add a.num b.num))))

def typed (t : Option IntTy) (r : Term) : Cond := match t with | some t => within t r | none => .tt

def guard (b : Bool) (c : Cond) : Cond := if b then c else .tt

/-- Does it never come to a value? -/
def Exp.dead : Exp → Bool
  | .halt | .recur _ => true
  | .bind x _ b => x.dead || b.dead
  | .ite _ a b => a.dead && b.dead
  | _ => false

/-- What is known of the value of e, put at place n, the first free one, and of the memory after it. -/
def fact (P : Prog) (n : Nat) : Exp → Cond
  | .atom a => guard (a.fits n) (.and (.eq (.val n) a.num) (.eq (.len n) a.len))
  | .test c => guard (c.fits n) (.or (.and c (.eq (.val n) (.lit 1))) (.and (.not c) (.eq (.val n) (.lit 0))))
  | .arith op t _ a b => guard (a.fits n && b.fits n) (gives op t a b (.val n))
  | .cast t _ a => guard (a.fits n) (.and (within t (.val n)) (.eq (.val n) a.num))
  | .wrap t a => guard (a.fits n) (wrapped t a.num (.val n))
  | .get t k _ a i => match t with
    | some t => .and (within t (.val n)) (guard (a.fits n && i.fits n) (.eq (.val n) (.mem t k a i.num)))
    | none => .tt
  | .set t k _ a i v => match t with
    | some t => guard (a.fits n && i.fits n && v.fits n) (wrapped t v.num (.mem t k a i.num))
    | none => .tt
  | .load t k a => .and (within t (.val n)) (guard (a.fits n) (.eq (.val n) (.mem t k a (.lit 0))))
  | .store t k a v => guard (a.fits n && v.fits n) (wrapped t v.num (.mem t k a (.lit 0)))
  | .other _ _ t _ => typed t (.val n)
  | .len a => guard (a.fits n) (.eq (.val n) a.len)
  | .new _ k _ => guard (k.fits n) (.eq (.len n) k.num)
  | .ite c a b => guard (c.fits n && c.clean ((writes P a).join (writes P b))) (.or (.and c (fact P n a)) (.and (.not c) (fact P n b)))
  | .halt | .recur _ => .ff
  | .bind x _ b => if x.dead || b.dead then .ff else .tt
  | .call _ f args => match P[f]? with
    | some d => guard (args.all (·.fits n) && decide (args.length = d.arity)) (d.post.inst 0 (args ++ [.var n]))
    | none => .tt
  | _ => .tt

/-- The parts of a condition that all hold if it does. -/
def ands : Cond → List Cond
  | .and a b => ands a ++ ands b
  | .tt => []
  | c => [c]

/-- The facts about the first n places that still hold when w was written. -/
def keep (n : Nat) (w : Touch) (F : List Cond) : List Cond :=
  (F.flatMap ands).filter fun c => c.fits n && c.clean w

/-- `post = (k, q)`: q must hold of the first k places and the value (place k). -/
abbrev Post := Option (Nat × Cond)

/-- `(b, m, inv)`: the loop around has m variables from place b on. -/
abbrev Loop := Option (Nat × Nat × Cond)

/-- The least number written out that F shows a not to be above, if there is one below 2^48. Only a proposal. -/
def least (F : List Cond) (a : Atom) : Int :=
  let ok := fun (n : Int) => entails F (.le a.num (.lit n))
  match [2, 4, 8, 12, 16, 20, 24, 28, 32, 40, 48].find? fun k => ok (2 ^ k) with
  | none => 0
  | some k => if k > 8 then 2 ^ k else
    (List.range k).foldl (fun n j => if ok (n - 2 ^ (k - 1 - j)) then n - 2 ^ (k - 1 - j) else n) (2 ^ k)

/-- Is a from 0 to A, and b from 0 to B? -/
def upto (F : List Cond) (a b : Atom) (A B : Int) : Bool :=
  entails F (.and (.and (.le (.lit 0) a.num) (.le a.num (.lit A))) (.and (.le (.lit 0) b.num) (.le b.num (.lit B))))

/-- A product of two that are not written out: one is from 0 to A, the other from 0 to (the largest number of the type) / A. -/
def product (F : List Cond) (op : Op) (t : IntTy) (a b : Atom) : Bool :=
  op == .mul && (times a b).isNone && ([4, 8, 12, 16, 20, 24, 28, 32, 40, 48].map (fun k => (2 : Int) ^ k) ++ [least F a]).any fun A =>
    decide (0 < A) && upto F a b A (t.hi / A)

def needless (F : List Cond) (op : Op) (t : IntTy) (a b : Atom) : Bool := entails F (needs op t a b) || product F op t a b

def inside (a i : Atom) : Cond := .and (.le (.lit 0) i.num) (.le (.add i.num (.lit 1)) a.len)

/-- Is all it says of the kind k of memory about indexes written out that F shows not to be i? -/
def Term.beside (F : List Cond) (k : Nat) (i : Atom) : Term → Bool
  | .lit _ | .val _ | .len _ => true
  | .mem _ m _ j => m != k && (match j with | .lit _ | .val _ => true | _ => false) || match j with
    | .lit j => decide (0 ≤ j) && entails F (.or (.le (.add i.num (.lit 1)) (.lit j)) (.le (.lit (j + 1)) i.num))
    | _ => false
  | .add a b | .sub a b => a.beside F k i && b.beside F k i
  | .mul _ a => a.beside F k i

def Cond.beside (F : List Cond) (k : Nat) (i : Atom) : Cond → Bool
  | .tt | .ff => true
  | .le a b => a.beside F k i && b.beside F k i
  | .and a b | .or a b => a.beside F k i && b.beside F k i
  | .not a => a.beside F k i

/-- What F tells after e besides `keep` and `fact`: of elements that e did not write, and of how large a product is. -/
def besides (n : Nat) (F : List Cond) : Exp → List Cond
  | .set _ k _ _ (.var i) _ => (F.flatMap ands).filter fun c => !c.clean (.one k) && c.fits n && c.beside F k (.var i)
  | .arith .mul _ _ a b => if (times a b).isSome then [] else
    let A := least F a; let B := least F b
    if 0 < A && 0 < B && upto F a b A B then [.le (.val n) (.lit (A * B))] else []
  | _ => []

def postOk (P : Prog) (n : Nat) (F : List Cond) (post : Post) (e : Exp) : Bool :=
  match post with
  | none => true
  | some (k, q) => entails (fact P n e :: (besides n F e ++ keep n (writes P e) F)) (q.inst k [.var n])

/-- n places are in scope, and F holds of them. -/
def check (P : Prog) (n : Nat) (F : List Cond) (post : Post) (loop : Loop) : Exp → Bool
  | .arith op t chk a b => (chk.isKept || needless F op t a b) && postOk P n F post (.arith op t chk a b)
  | .cast t chk a => (chk.isKept || entails F (within t a.num)) && postOk P n F post (.cast t chk a)
  | .get t k chk a i => (chk.isKept || entails F (inside a i)) && postOk P n F post (.get t k chk a i)
  | .set t k chk a i v => (chk.isKept || entails F (inside a i)) && postOk P n F post (.set t k chk a i v)
  | .halt => true
  | .ite c a b => check P n (c :: F) post loop a && check P n (.not c :: F) post loop b
  | .bind x says body =>
    check P n F (some (n, says)) none x && check P (n + 1) (says :: fact P n x :: (besides n F x ++ keep n (writes P x) F)) post loop body
  | .loop inits inv _ body =>
    entails F (inv.inst n inits) && check P (n + inits.length) (inv :: keep n (writes P body) F) post (some (n, inits.length, inv)) body
  | .recur args => match loop with
    | none => false
    | some (b, m, inv) => decide (args.length = m) && entails F (inv.inst b args)
  | .call chk f args => match P[f]? with
    | none => false
    | some d => (chk.isKept || entails F (d.pre.inst 0 args)) && postOk P n F post (.call chk f args)
  | e => postOk P n F post e

def checkFun (P : Prog) (d : Fun) : Bool :=
  (writes P d.body).sub d.touch && check P d.arity [d.pre] (some (d.arity, d.post)) none d.body

def checkProg (P : Prog) : Bool := (P.map fun d => Task.spawn fun _ => checkFun P d).all (·.get)

end Ki
