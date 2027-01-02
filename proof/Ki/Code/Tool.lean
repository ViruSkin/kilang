import Ki.Code.Read
import Ki.Code.Sym
import Ki.Code.Arm
import Ki.Code.Rv
import Ki.Join.Tool
/-!
  ki-check code FILE TEXT LIST [show|join]
FILE: the program as `kic x86_64 PROG FILE names` writes it; TEXT, LIST: what `kic x86_64 PROG TEXT why 2> LIST` writes.
Each function that `Low` has words for is compared with its machine code; what is confirmed is so by `Ki.Code.checked`: the last word is
that of `checkCode` over all of them together.
-/
namespace Ki.Code.Tool
open Ki.Read (S parse claims)
open Ki.Code.Read

/-- The list of the checks for `ki-check code`: what became of a check in the copy number g of a function with type parameters is at the number
c + 2 g (`Def.copy`); at c is what `claims` says, of all copies together. -/
def ofCopies (t : String) (m : Ki.Read.Claims) : Ki.Read.Claims := Id.run do
  let mut m := m
  for l in t.splitOn "\n" do
    if let [k, p, c, g, o] := l.splitOn " " then
      if let (1, some p, some c, some (g + 1)) := (k.length, p.toNat?, c.toNat?, g.toNat?) then m := m.insert (k.front, p, c + 2 * (g + 1)) (o = "1")
  return m

/-- The lines `U PLACE COPY G NAME K` of the list: `Tab.cleans`. NAME is where the variable is named in the text. -/
def freed (text : ByteArray) (t : String) : Std.HashMap (Nat × Nat) (List (String × Nat)) := Id.run do
  let mut m : Std.HashMap (Nat × Nat) (List (String × Nat)) := {}
  for l in t.splitOn "\n" do
    if let ["U", p, c, g, n, k] := l.splitOn " " then
      if let (some p, some c, some g, some n, some k) := (p.toNat?, c.toNat?, g.toNat?, n.toNat?, k.toNat?) then
        let mut e := n
        while (text[e]?.map fun b => b > 32 && b != 40 && b != 41 && b != 59).getD false do e := e + 1
        -- 1: a value that waits for the operands after it (`inTurn`)
        let v := (if n = 1 then "%" else (String.fromUTF8? (text.extract n e)).getD "", k)
        m := m.insert (p, c + 2 * g) (v :: m.getD (p, c + 2 * g) [])
  return m

/-- The lines `E PLACE COPY G FIELD` and `K PLACE COPY G 0` of the list: `Tab.held`, `Tab.keep'`. -/
def heldBy (t : String) : Std.HashMap (Nat × Nat) (List Nat) × Std.HashSet (Nat × Nat) := Id.run do
  let mut m : Std.HashMap (Nat × Nat) (List Nat) := {}
  let mut k : Std.HashSet (Nat × Nat) := {}
  for l in t.splitOn "\n" do
    if l.startsWith "E " || l.startsWith "K " then
      if let some [p, c, g, j] := (l.splitOn " " |>.drop 1).mapM (·.toNat?) then
        if l.startsWith "E " then m := m.insert (p, c + 2 * g) (m.getD (p, c + 2 * g) [] ++ [j]) else k := k.insert (p, c + 2 * g)
  return (m, k)

/-- The lines `G PLACE COPY G TYPES` of the list: `Tab.told'`. -/
def toldBy (types : Std.HashMap String S) (t : String) : Std.HashMap (Nat × Nat) (List Ki.Read.Ty) := Id.run do
  let mut m : Std.HashMap (Nat × Nat) (List Ki.Read.Ty) := {}
  for l in t.splitOn "\n" do
    if l.startsWith "G " then
      let ws := l.splitOn " "
      if let some [p, c, g] := (ws.drop 1 |>.take 3).mapM (·.toNat?) then
        m := m.insert (p, c + 2 * g) ((parse (" ".intercalate (ws.drop 4)).toUTF8).map fun s => resolve types [] (typ' s))
  return m

/-- The names of the functions in the file with their addresses, and where the code of the file lies in memory. -/
def symbols (b : ByteArray) : Std.HashMap String Nat × Nat := Id.run do
  let mut m : Std.HashMap String Nat := {}
  let shoff := le b 40 8
  let mut base := 0
  for i in List.range (le b 56 2) do
    let p := le b 32 8 + i * 56
    if le b p 4 = 1 && le b (p + 4) 4 % 2 = 1 then base := le b (p + 16) 8 - le b (p + 8) 8
  for i in List.range (le b 60 2) do
    let s := shoff + 64 * i
    if le b (s + 4) 4 = 2 then
      let names := le b (shoff + 64 * le b (s + 40) 4 + 24) 8
      let off := le b (s + 24) 8
      for j in List.range (le b (s + 32) 8 / 24) do
        let e := off + 24 * j
        let mut k := names + le b e 4
        let k0 := k
        while ((b[k]?).getD 0) != 0 do k := k + 1
        if le b (e + 4) 1 % 16 = 2 then m := m.insert ((String.fromUTF8? (b.extract k0 k)).getD "") (le b (e + 8) 8)
  return (m, base)

/-- The instructions from lo to hi, and where strings lie among them: after `lea r, [rip + d]; jmp` over it. -/
def sweep (code : Nat → Option (Ins × Nat)) (lo hi : Nat) : Array (Nat × Ins) × List Nat := Id.run do
  let mut ins : Array (Nat × Ins) := #[]
  let mut strs : List Nat := []
  let mut p := lo
  let mut was := 0
  -- the places past 2^48 are those of a jump by a table (`tableStep`)
  while p < hi || p ≥ 2 ^ 48 do
    match code p with
    | some (i, nx) =>
      ins := ins.push (p % 2 ^ 48, i)
      let q := p
      p := nx
      if let .jmp t := i then if q < was && was < t && was < nx + 64 then strs := was :: strs; p := t
      was := match i with | .imm _ v => v.toNat | _ => 0
    | none => p := hi
  return (ins, strs.reverse)

/-- The registers that an instruction changes. -/
def regsOf : Ins → List Nat
  | .mov d _ | .imm d _ | .lea d _ | .load _ _ d _ | .fsload d _ | .args d | .lose d | .alui _ d _ | .alu _ d _ | .zero d | .imul d _ | .shi _ d _ | .shc _ d | .set _ d | .carry d | .zx8 d _ | .zx32 d _ => [d.val]
  | .pop d => [d.val, 4]
  | .xchg d s => [d.val, s.val]
  | .push _ => [4]
  | .count => [1, 2]
  | .land => []
  | .mulu _ | .muls _ | .divu _ | .divs _ | .cqo => [0, 2]
  | .sys => [0, 1, 11]
  | .movs => [1, 6, 7]
  | .absload d _ => [d.val]
  | .piece _ | .call _ | .callr _ | .go _ | .gor _ => (List.range 33).filter fun r => r < 16 || 21 < r
  | .bin _ d _ _ | .bini _ d _ _ | .ext _ _ d _ | .cset _ d => [d.val]
  | .svc => [0]
  | _ => []

/-- x86-64: the variables of the frame that are in the registers 8 to 11 too (`twinOf`): from which place of the code on, which. They are loaded together, at the beginning of a function and after each call, r11 first,
then r10, r9 and r8 as far as there are so many; a function of the program may hold others (closures), each with its own. -/
def ownOf (ins : Array (Nat × Ins)) : Array (Nat × List Nat) := Id.run do
  let at' (i : Nat) (r : Nat) : Option Nat := match ins[i]? with
    | some (_, .load 8 _ d { base := 5, index := none, disp }) => if d.val = r && 0 ≤ disp.toInt && disp.toInt % 8 = 0 then some (1000 + 16 * (disp.toNat / 8) + r) else none
    | _ => none
  let mut out : Array (Nat × List Nat) := #[]
  for h : i in [0:ins.size] do
    let (p, x) := ins[i]
    if let .push d := x then if d.val = 5 then out := out.push (p, [])
    if let some a := at' i 11 then
      let rest := match at' (i + 1) 10 with
        | none => []
        | some b => match at' (i + 2) 9 with
          | none => [b]
          | some c => match at' (i + 3) 8 with | none => [b, c] | some d => [b, c, d]
      -- a function called by its address has that in r11
      match ins[i + 1 + rest.length]? with
      | some (_, .callr _) => pure ()
      | _ => out := out.push (p, a :: rest)
  return out

def ownAt (own : Array (Nat × List Nat)) (p : Nat) : List Nat := ((own.toList.takeWhile (·.1 ≤ p)).getLast?.map (·.2)).getD []

/-- Hints: the places jumped back to, each with the slots written and the registers changed before the last jump back to it, and whether a
loop surely begins there: a jump from before goes there, or there is no other loop in it. -/
def loops (code : Nat → Option (Ins × Nat)) (lo hi : Nat) (twins : Bool) : List (Nat × List Int × List Nat × Bool) := Id.run do
  let ins := (sweep code lo hi).1
  let mut back : Std.HashMap Nat Nat := {}
  -- the jump back to the second branch of a `par`, some instructions after its end, makes no loop
  let mut par := 0
  -- in a function that is long, a jump may go by way of another that stands in an island (isle in kic.ki)
  let on (t : Nat) : Nat := if hi - lo < 400000 then t else match code t with
    | some (.jmp u, _) => u
    | some (.imm _ _, n) => match code n with | some (.jmp u, _) => u | _ => t
    | _ => t
  -- the jump of an island is no jump back of its own: nothing runs into it, and those that go to it are taken as going on to where it goes
  let mut isles : Std.HashSet Nat := {}
  if hi - lo ≥ 400000 then
    for (_, i) in ins do
      match i with | .jmp t | .jcc _ t | .jca _ t | .jz _ _ t => if on t != t then isles := isles.insert t | _ => pure ()
  let ends : Ins → Bool := fun i => match i with | .jmp _ | .ret | .back => true | _ => false
  let mut last := Ins.nop
  let mut past := Ins.nop
  for (q, i) in ins do
    let slot := isles.contains q && ends last || isles.contains (q - 1) && ends past
    past := last
    last := i
    if slot then continue
    let i : Ins := match i with | .jmp t => .jmp (on t) | .jcc c t => .jcc c (on t) | .jca c t => .jca c (on t) | .jz a b t => .jz a b (on t) | _ => i
    match i with
    | .piece k => par := if (ops[k - 4]?).any (·.name.endsWith "par-done") then 7 else 0
    | .jmp t => if t ≤ q && lo ≤ t && par = 0 then back := back.insert t q
                par := 0
    | .jcc _ t | .jca _ t | .jz _ _ t => if t ≤ q && lo ≤ t then back := back.insert t q
    | _ => par := par - 1
  -- where a jump from before goes
  let mut ahead : Std.HashSet Nat := {}
  for (p, i) in ins do if let some t := (match i with | .jmp t | .jcc _ t | .jca _ t | .jz _ _ t => some t | _ => none) then if p < t then ahead := ahead.insert t
  let own := if twins then ownOf ins else #[]
  let mut out := []
  for (h, l) in back.toList do
    -- the first instruction from h on
    let mut a := 0
    let mut z := ins.size
    while a < z do
      let m := (a + z) / 2
      if (ins[m]?.map (·.1)).getD 0 < h then a := m + 1 else z := m
    let mut ds : Std.HashSet Int := {}
    let mut rs : Std.HashSet Nat := {}
    let mut inner := true
    let mut k := a
    while k < ins.size do
      let (p, i) := ins[k]!
      if p > l then break
      if h < p && back.contains p then inner := false
      match i with
      | .store 8 { base := 5, index := none, disp } _ => ds := ds.insert disp.toInt
      | _ => pure ()
      for r in regsOf i do rs := rs.insert r
      k := k + 1
    out := (h, ds.toList, ownAt own h ++ rs.toList, inner || ahead.contains h) :: out
  return out

/-- The same for a guard at i: its body begins after the nop that follows `guardEnter`, and its errors go to its `guardLand`. -/
def guards (ins : Array (Nat × Ins)) (i : Nat) : Option (Nat × Nat × List Int) := do
  let (_, .piece k) ← ins[i]? | none
  if !(ops[k - 4]?).any (["guard-enter", "arm guard-enter", "rv guard-enter"].contains ·.name) then none
  let (q, _) ← ins[i + 2]?
  let rec go : List (Nat × Ins) → Nat → List Int → Option (Nat × List Int)
    | [], _, _ => none
    | (p, .land) :: r, n, ws => if n = 0 then some (p, ws.eraseDups) else go r (n - 1) ws
    | (_, .piece j) :: r, n, ws => go r (if j = k then n + 1 else n) ws
    | (_, .store 8 { base := 5, index := none, disp } _) :: r, n, ws => go r n (disp.toInt :: ws)
    | _ :: r, n, ws => go r n ws
  let (p, ws) ← go (ins.toList.drop (i + 1)) 0 []
  return (q, p, ws)

/-- Hints: where the body of a `try` begins (rsp, r15 and r14 are kept in three slots), where its errors go (rsp comes back), and the
slots written between. -/
def tries (ins : Array (Nat × Ins)) : List (Nat × Nat × List Int) := Id.run do
  let mut r := []
  -- words saved on the stack below the frame: the arguments, gone when the call is made
  let below := (List.range 256).map fun (i : Nat) => -8 * ((i : Int) + 1)
  for i in List.range ins.size do
    if let some x := guards ins i then r := x :: r
    match ins[i]?, ins[i + 1]?, ins[i + 6]? with
    | some (_, .mov 0 4), some (_, .store 8 { base := 5, index := none, disp } 0), some (q, _) =>
      let rest := (ins.toList.drop (i + 6))
      let back := (rest.zip (rest.drop 1)).find? fun ((_, a), (_, b)) => match a, b with
        | .load 8 _ 6 { base := 5, index := none, disp := d }, .mov 4 6 => d == disp
        | _, _ => false
      if let some ((h, _), _) := back then
        r := (q, h, ((rest.takeWhile (·.1 != h)).filterMap fun (_, i) => match i with
          | .store 8 { base := 5, index := none, disp } _ => some disp.toInt
          | _ => none).eraseDups) :: r
    | _, _, _ => pure ()
    -- what kic frees when an error leaves: from two nops on, to where the stack is again as at the beginning
    match ins[i]?, ins[i + 1]?, ins[i + 2]? with
    | some (_, .nop), some (_, .nop), some (q, _) =>
      let rest := (ins.toList.drop (i + 2))
      let back := (rest.zip (rest.drop 1)).find? fun ((_, a), (_, b)) => match a, b with
        | .mov 4 5, _ => true
        | .load 8 _ 0 { base := 5, index := none, .. }, .mov 4 0 => true
        | _, _ => false
      if let some ((h, _), (_, b)) := back then
        -- at the frame of the function: what was saved below it is lost
        let below := match b with | .mov 4 0 => [] | _ => below
        r := (q, h, ((rest.takeWhile (·.1 != h)).filterMap fun (_, i) => match i with
          | .store 8 { base := 5, index := none, disp } _ => some disp.toInt
          | _ => none).eraseDups ++ below) :: r
    | _, _, _ => pure ()
  return r

def ty (t : IntTy) : String := s!"{if t.signed then "i" else "u"}{t.bits}"
def tm : Tm → String
  | .sym n t => s!"${n}:{ty t}"
  | .lit w => toString w.toInt
  | .bin o a b => s!"({((repr o).pretty.splitOn ".").getLastD ""} {tm a} {tm b})"
  | .cc c k a b => s!"[{((repr c).pretty.splitOn ".").getLastD ""} {((repr k).pretty.splitOn ".").getLastD ""} {tm a} {tm b}]"
  | .ext t a => s!"{ty t}<{tm a}>"
def slots (f : List (Int × Tm)) : String := " ".intercalate (f.map fun (o, v) => s!"{o}={tm v}")

def event (C : Ctx) (σ : Sym) : String :=
  match runEv C.code far σ with
  | some (.br c y n) => s!"br {tm c} yes {y.pc} no {n.pc}"
  | some (.trap _) => "trap"
  | some (.ret _ σ) => s!"ret {(σ.reg 0).map tm} sp {(σ.reg 4).map tm} bp {(σ.reg 5).map tm} r14 {(σ.reg 14).map tm} {(σ.slot 0).map tm}"
  | some (.call _ t _ _) => s!"call {t}"
  | some (.callr _ t _ _) => s!"call of {tm t}"
  | some (.load w _ _ a σ) => s!"load {w} {tm a} before {σ.pc}"
  | some (.store w a v σ) => s!"store {w} {tm a} {tm v} before {σ.pc}"
  | some (.fsload d _ _ σ) => s!"load of r{d} from the words of the thread before {σ.pc}"
  | some (.args d _ σ) => s!"the arguments of the program to r{d} before {σ.pc}"
  | some (.piece k _ σ) => s!"piece {k} after {σ.pc} given {(pieceRegs k).map fun r => (σ.reg r).map tm}"
  | some (.movs nx σ) => s!"move of {(σ.reg 1).map tm} bytes from {(σ.reg 6).map tm} to {(σ.reg 7).map tm} before {nx}"
  | some (.sys l nx σ) => let σ := σ.view l;  s!"system call {(σ.reg 0).map tm} of {(σ.reg 7).map tm} {(σ.reg 6).map tm} {(σ.reg 2).map tm} {(σ.reg 10).map tm} before {nx}"
  | some (.go _) => "go"
  | none => let last := (trace C.code far σ).getLast?; s!"none at {(last.map Sym.pc).getD 0}"

/-- For work on it: the innermost expression at which `walk` refuses, and where the machine goes from there. -/
partial def probe (C : Ctx) (H : Hand) (L : Option Loop) (e : Exp) (env : List Tm) (σ : Sym) : String :=
  let regs := " ".intercalate (σ.regs.zipIdx.filterMap fun (r, i) => r.map fun r => s!"r{i}={tm r}")
  let here := fun (_ : Unit) => s!"{(((repr e).pretty 200).replace "Ki.Code." "").replace "{ top := 63, signed := false }" "u64" |>.take 300}\n  env {env.map tm}\n  regs {regs}\n  frame {slots σ.frame}\n  facts {repr σ.facts}\n  pc {σ.pc} event {event C σ}"
  match e with
  | .bind x b => match walk C H none x env σ with
    | some (some (vs, σ)) => probe C H L b (env ++ vs) σ
    | _ => probe C H none x env σ
  | .ite a x y => match atomT env a, runEv C.code far σ with
    | some a, some (.br c yes no) =>
      let zero := fun (σ : Sym) => σ.known a 0
      let one := fun (σ : Sym) => if canonT σ.facts truth a then σ.known a 1 else σ
      let ways := if c = truthy σ.facts a then some (one yes, zero no) else if c = falsy σ.facts a then some (one no, zero yes) else none
      match ways with
      | none => here ()
      | some (s, t) => match walk C H L x env s, walk C H L y env t with
        | none, _ => probe C H L x env s
        | _, none => probe C H L y env t
        | some (some (va, a)), some (some (vb, b)) => s!"the ways do not meet: {a.pc} {va.map tm} {b.pc} {vb.map tm} in {here ()}"
        | _, _ => here ()
    | _, _ => here ()
  | .loop ts inits body => match inits.mapM (atomT env), runTo C.code (fun p => C.head p && (p != σ.pc || C.again p)) far σ with
    | some vs, some σ =>
        let ps := placesOf σ (match (σ.reg 5).bind Tm.off with | some b => (C.writes σ.pc).map (· + b) | none => []) (C.changes σ.pc) vs
        let sp := ((σ.reg 4).bind Tm.off).getD 0
        let slots := slotsOf σ ps.1 (-1000000000) (vs.zip (heldsOf σ ps.2 15 vs))
        let names := fresh ts σ.n
        let h := { headOf σ ps.1 ps.2 slots names vs with frame := (headOf σ ps.1 ps.2 slots names vs).frame.filter fun (o, _) => decide (sp ≤ o) }
        if ({ σ := h, n := σ.n, ts } : Loop).suits σ vs then probe C H (some { σ := h, n := σ.n, ts }) body (env ++ names) h else s!"head {repr slots} {repr ps.1} {here ()}"
    | _, _ => here ()
  | .try body hand =>
    match (runTo C.code (fun p => (C.catch' p).isSome && p != σ.pc) far σ).bind fun σ => (C.catch' σ.pc).map (σ, ·) with
    | none => s!"where does the try begin? {here ()}"
    | some (σ, q, ws) =>
      let b := ((σ.reg 5).bind Tm.off).getD 0
      let sp := ((σ.reg 4).bind Tm.off).getD 0
      let ns := fresh [tu64, tu64, tu64] σ.n
      let l : Loop := { σ := { pc := q, regs := (List.finRange 33).map fun (r : Reg) => if r = 3 then ns[0]? else if r = 5 then σ.reg 5 else if r = 14 then ns[1]? else if r = 15 then ns[2]? else if 16 ≤ r.val ∧ r.val ≤ 21 ∧ !(C.changes q).contains r.val then σ.reg r else twinOf (some b) (C.changes q) (σ.frame.filter fun (o, _) => decide (sp ≤ o) && !(ws.map (· + b)).contains o) r.val
                               fl := none
                               frame := σ.frame.filter fun (o, _) => decide (sp ≤ o) && !(ws.map (· + b)).contains o
                               low := σ.low, n := σ.n + 3, facts := σ.facts }, n := σ.n, ts := [tu64, tu64, tu64] }
      if (walk C (.catch l) none body env σ).isNone then s!"in the try, handler {q}: {probe C (.catch l) none body env σ}"
      else s!"in the handler {probe C H L hand (env ++ ns) l.σ}"
  | .recur args => match L with
    | some L => s!"recur; head {slots L.σ.frame}\n {here ()} \n at the head {repr ((runTo C.code (· == L.σ.pc) far σ).map fun σ => slots σ.frame)} differ: {(runTo C.code (· == L.σ.pc) far σ).map fun σ => match args.mapM (atomT env) with
        | none => "?"
        | some vs => s!"canon {canonAll σ.facts L.ts vs} " ++ ((List.finRange 33).filterMap fun r => match L.σ.reg r with | none => none | some w => if L.same vs w (σ.reg r) then none else some s!"r{r.val} {tm w} is {(σ.reg r).map tm}").toString ++
          (L.σ.frame.filterMap fun (o, w) => if L.same vs w (σ.slot o) then none else some s!"{o} {tm w} is {(σ.slot o).map tm}").toString}"
    | none => "recur?"
  | _ => here ()

/-- Does the text have a `(guard ` in it (`has-guard` in kic.ki)? The program then says so to `load-fn`. -/
def hasGuard (b : ByteArray) : Bool := Id.run do
  let w := "(guard".toUTF8
  for i in [0:b.size - 7] do
    if b.get! i = 40 && b.get! (i + 6) ≤ 32 && (List.range 6).all fun k => b.get! (i + k) = w.get! k then return true
  return false

def main (args : List String) : IO UInt32 := do
  let file :: text :: list :: rest := args | IO.eprintln "ki-check code FILE TEXT LIST"; return 2
  let bytes ← IO.FS.readBinFile text
  let lines ← IO.FS.readFile list
  let cl := ofCopies lines (claims lines)
  let elf ← IO.FS.readBinFile file
  let (syms, base) := symbols elf
  let rv := le elf 18 2 = 243
  let arm := rv || le elf 18 2 = 183
  let code := if rv then Rv.decode elf base else if arm then Arm.decode elf base else decode elf base
  let ends := (syms.toList.map (·.2)).mergeSort
  let forms := parse bytes
  let mut tab : Tab := { arm, rv, claims := cl, file := elf, base, text := bytes, cleans := freed bytes lines }
  let mut defs : List Def := []
  let mut why : List (String × String) := []
  let mut total := 0
  -- the types in what kic adds to a program (from S on) are numbered before those of the program
  let added := ((lines.splitOn "\n").findSome? fun l => match l.splitOn " " with | ["S", n] => n.toNat? | _ => none).getD bytes.size
  let (own, more) := forms.partition (·.pos < added)
  for x in more ++ own do
    let d := if x.head = "publish" then x.kids.getD 1 default else x
    if d.head = "deftype" && !tab.nums.contains (d.kids.getD 1 default).word then tab := { tab with nums := tab.nums.insert (d.kids.getD 1 default).word tab.nums.size, types := tab.types.insert (d.kids.getD 1 default).word d }
  tab := { tab with told' := toldBy tab.types lines, held := (heldBy lines).1, keep' := (heldBy lines).2 }
  for x in forms do
    let d := if x.head = "publish" then x.kids.getD 1 default else x
    if d.head = "defn" && !(genNames d).isEmpty then tab := { tab with gens := tab.gens.insert (d.kids.getD 1 default).word d }
    if d.head = "defn" then
      if d.expands || !syms.contains (d.kids.getD 1 default).word then continue
      match define tab.types x with
      | .ok f => defs := f :: defs; tab := { tab with fns := tab.fns.insert f.name f }
      | .error e => total := total + 1; why := ((d.kids.getD 1 default).word, e) :: why
  -- the functions with type parameters: `T K TYPES` is their copy K, whose symbol is `f.K`
  let mut copies : Std.HashMap Nat String := {}
  for (n, _) in syms.toList do if let f :: k :: _ := n.splitOn "." then if let some k := k.toNat? then copies := copies.insert k f
  for l in lines.splitOn "\n" do
    if l.startsWith "T " then
      if let some k := ((l.splitOn " ").getD 1 "").toNat? then
        if let some d := (copies.get? k).bind tab.gens.get? then
          let f := (copies.get? k).getD ""
          let ts := (parse (" ".intercalate ((l.splitOn " ").drop 2)).toUTF8).map fun s => resolve tab.types [] (typ' s)
          match define tab.types d ts k with
          | .ok f => defs := f :: defs; tab := { tab with fns := tab.fns.insert f.name f }
          | .error e => total := total + 1; why := (s!"{f}.{k}", e) :: why
  defs := defs.reverse
  for f in defs do
    for (x, (_, u)) in (((f.d.field ":in").map S.kids).getD []).zip f.params do
      for c in [0, 1] do
        for j in tab.held.getD ((x.kids.getD 0 default).pos, f.copy c) [] do
          if let .ref (.name n as) := u then
            if let some (false, [(_, fs, _)]) := shape tab.types n as then
              if let some (g, _) := fs[j]? then tab := { tab with fixed := tab.fixed.insert (n, g) }
  -- the copies that are in the file; those that cannot be read or are not confirmed go, and with them those that call them
  let symName := fun (f : Def) (c : Nat) =>
    let n := if f.inst = 0 then f.name else s!"{(f.d.kids.getD 1 default).word}.{f.inst}"
    if c = 1 then n ++ ".chk" else n
  let mut todo : List (Def × Nat) := defs.flatMap fun f => (if f.pre then [(f, 0), (f, 1)] else [(f, 0)]).filter fun (f, c) => syms.contains (symName f c)
  total := total + todo.length
  let mut good : List (Def × Nat) := []
  let mut again := true
  let mut result := false
  let mut code' : List Fun := []
  let mut hints : Std.HashMap Nat (List Int × List Nat × Bool) := {}
  let mut caught : Std.HashMap Nat (Nat × List Int) := {}
  -- the registers for variables that are written in a try: where its errors go they hold what nobody knows
  let mut lost : Std.HashMap Nat (List Nat) := {}
  let mut consts : Std.HashSet Nat := {}
  let times := rest.contains "times"
  let tell (t : Nat) (w : String) : IO Unit := do
    let u ← IO.monoMsNow
    if times && u - t > 200 then IO.println s!"time {u - t} ms {w}"; (← IO.getStdout).flush
  for (f, c) in todo do
    let t0 ← IO.monoMsNow
    let a := syms.getD (symName f c) 0
    let z := (ends.find? (a < ·)).getD (base + elf.size)
    for (h, w) in loops code a z (!arm) do hints := hints.insert h w
    let ins := (sweep code a z).1
    for (q, w) in tries ins do
      caught := caught.insert q w
      let rs := (ins.toList.flatMap fun (p, i) => if q ≤ p && p < w.1 then (regsOf i).filter (16 ≤ ·) else []).eraseDups
      lost := lost.insert w.1 ((lost.getD w.1 [] ++ rs ++ if arm then [] else ownAt (ownOf ins) w.1).eraseDups)
    for (_, i) in ins do if let .imm _ v := i then consts := consts.insert v.toNat
    let frame := ((ins.toList.takeWhile fun (_, i) => match i with | .mov 5 4 => false | _ => true).foldl (fun (n, was) (_, i) => match i with
      | .alui .sub 4 v => (n + v.toNat, 0) | .bini .sub 4 4 v => (if v = 16 || rv && v = 48 then n else n + v.toNat, 0)
      | .imm _ v => (n, v.toNat) | .bini .add _ _ v => (n, was + v.toNat) | .bin .sub 4 4 _ => (n + was, 0) | _ => (n, was)) (0, 0)).1
    tab := { tab with frames := tab.frames.insert (f.name, f.copy c) frame, strs := tab.strs.insert (f.name, f.copy c) (sweep code a z).2 }
    tell t0 s!"to look at {symName f c}"
  -- what a program without a library says of itself (one with a library: another number, and it is not confirmed)
  let target := if rv then 1 else if arm then 0 else 2
  tab := { tab with id := if hasGuard tab.text then target + 17 else target + 1 }
  -- the values of functions: their entries; those with `:pre` have a jump before, of `far0` bytes
  let far0 := if arm then 4 else 9
  let mut entry0 : Std.HashMap Nat String := {}
  for (f, c) in todo do if c = 0 then entry0 := entry0.insert (syms.getD (symName f 0) 0) f.name
  for v in consts.toList do
    if let some (.jmp t, _) := code (v - far0) then if let some f := entry0.get? t then tab := { tab with vals := tab.vals.insert f v }
  for (f, _) in todo do if !f.pre then tab := { tab with vals := tab.vals.insert f.name (syms.getD (symName f 0) 0) }
  while again do
    again := false
    good := todo
    tab := { tab with at' := Std.HashMap.ofList (todo.zipIdx.map fun ((f, c), i) => ((f.name, c), i)) }
    let mut read := []
    for (f, c) in todo do
      let t0 ← IO.monoMsNow
      let r := tab.fn f c
      if let .error e := r then if times then IO.println s!"{symName f c}: {e}"
      tell t0 s!"to read {symName f c}"
      read := (f, c, r) :: read
    read := read.reverse
    let mut bad : List String := []
    for (f, c, r) in read do
      if let .error e := r then why := (symName f c, e) :: why; bad := symName f c :: bad
    if !bad.isEmpty then
      todo := todo.filter fun (f, c) => !bad.contains (symName f c)
      again := true
      continue
    let vals := tab.vals
    let prog := read.filterMap fun (f, c, r) => r.toOption.map fun d => { d with at' := if c = 1 then [] else (vals.get? f.name).toList.map fun a => if f.pre then a - far0 else a }
    let entries := (todo.map fun (f, c) => syms.getD (symName f c) 0).toArray
    let hints' := hints
    let caught' := caught
    let lost' := lost
    let C : Ctx := { link := arm, dip := if rv then 48 else 16, code, prog, entry := fun i => entries.getD i 0, head := hints'.contains, writes := fun h => (hints'.getD h ([], [], false)).1, changes := fun h => (hints'.getD h ([], [], false)).2.1 ++ lost'.getD h [], again := fun h => (hints'.getD h ([], [], false)).2.2, catch' := caught'.get? }
    if times then
      for (((f, c), d), i) in (todo.zip prog).zipIdx do
        let t0 ← IO.monoMsNow
        if !checkFun C i d then IO.println s!"not confirmed: {symName f c}"
        tell t0 s!"to confirm {symName f c}"
    -- all of them at once; only if that fails, each by itself
    result := (checkAll C).val
    code' := prog
    if result then break
    let oks := (todo.zip prog).zipIdx.map fun (((f, c), d), i) => (symName f c, Task.spawn fun _ => checkFun C i d)
    bad := oks.filterMap fun (n, t) => if t.get then none else some n
    -- two variables of a loop that begin with the same value, one in a register: the other one may be it
    let ways := (todo.zip prog).zipIdx.filterMap fun (((f, c), d), i) => if !bad.contains (symName f c) then none else
      let a := entries.getD i 0
      let z := (ends.find? (a < ·)).getD (base + elf.size)
      let heads := (hints'.toList.map (·.1)).filter fun h => a ≤ h && h < z
      some (symName f c, Task.spawn fun _ => (heads.flatMap fun h => (List.range 8).map fun k => (h, 100 + k)).find? fun (h, k) =>
        checkFun { C with changes := fun g => if g = h then k :: C.changes g else C.changes g } i d)
    for (n, t) in ways do
      if let some (h, k) := t.get then
        let (ws, rs, more) := hints.getD h ([], [], false)
        hints := hints.insert h (ws, k :: rs, more)
        bad := bad.filter (· != n)
        again := true
    if !bad.isEmpty then
      for n in bad do why := (n, "NOT CONFIRMED") :: why
      if rest.contains "show" then
        for (((f, c), d), i) in (todo.zip prog).zipIdx do if bad.contains (symName f c) then IO.println s!"{symName f c} {i} {entries.getD i 0}: {probe C (.fn d.raises) none d.body (fresh d.params 10) (entrySym (C.entry i) C.link d.heap d.params)}"
      todo := todo.filter fun (f, c) => !bad.contains (symName f c)
      again := true
      continue
  if !rest.contains "sums" then for (n, e) in why.reverse do IO.println s!"{n}: {e}"
  if result then
    let (n, all, no) := Join.Tool.joined forms (good.map fun (f, c) => (f.d.kids.getD 1 default |>.word, f.inst, symName f c)) code' fun a bs => tab.holds a bs.length bs
    if rest.contains "join" then for x in no do IO.println s!"{x}: not joined"
    IO.println s!"from the text to the processor, one theorem: {n} functions of {all}"
  let no := (why.filter (·.2 = "NOT CONFIRMED")).length
  IO.println s!"machine code confirmed: {if result then good.length else 0} functions of {total}; refused {no}"
  return if no != 0 then 1 else if result && good.length = total then 0 else 2

end Ki.Code.Tool
