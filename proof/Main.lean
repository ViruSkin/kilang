import Ki.Sound
import Ki.Tune
import Ki.Code.Tool
import Ki.Own.Read
import Ki.Source
/-!
  ki-check TEXT LIST        TEXT, LIST: what `kic TARGET PROG.ki TEXT why 2> LIST` writes
  ki-check types TEXT       the types, regions, unique references, owners and effects: `Ki.Own.checked_safe`
  ki-check types TEXT why   ... and where each function that is refused goes wrong
  ki-check source PROG.ki TEXT LIB... [why]   is TEXT the program that was written? Macros are expanded and closures compared again (`Ki.Source`).
                              LIB: a directory of modules, +NAME: one more module, that of the system the program is for
  ... all | sums | show | good | read | times      for work on it
A line for each check left out that is not confirmed, then the sums. A check that the list does not name counts as left out;
functions that run in `kic` itself, for macros, are no part of the program. Exit: 0 all confirmed, 1 not all, 2 it cannot be done.
What is confirmed is so by `Ki.checked_never_wrong`: the last word is that of `checkProg` over the whole program.
-/
open Ki Ki.Read

def count (l : List (Char × Nat)) : Std.HashMap (Char × Nat) Nat := l.foldl (fun m x => m.insert x (m.getD x 0 + 1)) {}

def main (args : List String) : IO UInt32 := do
  if let "code" :: r := args then return ← Ki.Code.Tool.main r
  if let "types" :: text :: more := args then
    let (said, ok) := Ki.Own.Read.check (← IO.FS.readBinFile text) !more.isEmpty
    for l in said do IO.println l
    return if ok then 0 else 1
  if let "source" :: prog :: text :: more := args then
    let libs := (more.filter fun x => x ≠ "why" && !x.startsWith "+").map System.FilePath.mk
    match ← Ki.Source.readAll prog libs ((more.filter (·.startsWith "+")).map fun x => (x.drop 1).toString) with
    | .error e => IO.eprintln e; return 2
    | .ok src =>
      let (said, ok) := Ki.Source.check src (forms (← IO.FS.readBinFile text)) (more.contains "why")
      for l in said do IO.println l
      return if ok then 0 else 1
  let text :: list :: rest := args | IO.eprintln "ki-check TEXT LIST | code FILE TEXT LIST | types TEXT"; return 2
  let bytes ← IO.FS.readBinFile text
  let cl := claims (← IO.FS.readFile list)
  -- all: each check of the list is looked at as if it had been left out
  let cl := if rest.contains "all" then cl.map fun _ _ => true else cl
  let forms := parse bytes
  let (t, order) := table forms cl
  let mut cl := cl.filter fun (k, _, _) _ => k != 'F'
  -- what runs in kic itself
  let inside : Std.HashSet Nat := Std.HashSet.ofList (forms.flatMap fun x => x.each fun s => if s.head = "defn" && s.expands then s.each fun s => [s.pos] else [])
  cl := cl.filter fun (_, p, _) _ => !inside.contains p
  let mut t := t.needs order
  -- the functions, each in two copies; a struct written as a whole keeps no field fixed: then all is read again
  let mut funs : Array Fun := #[]
  let mut unread : List (String × String) := []
  let mut again := true
  while again do
    again := false; funs := #[]; unread := []
    for n in order do
      let some f := t.fns.get? n | continue
      let nothing : Fun := { arity := f.params.length + f.more.length + f.olds.length + f.oldAt.length, pre := .tt, post := .tt, touch := .none, body := .halt }
      if !f.ok then funs := (funs.push nothing).push nothing; continue
      match t.fn f 0, t.fn f 1 with
      | .ok (a, w), .ok (b, _) =>
        funs := (funs.push a).push b
        for n in w do
          for (f, u) in t.fields (.name n []) do
            if u.fixed && !t.written.contains f then t := { t with written := t.written.insert f }; again := true
      | .error e, _ | _, .error e =>
        unread := (n, e) :: unread
        t := { t with fns := t.fns.insert n { f with ok := false } }
        funs := (funs.push nothing).push nothing
    if again then t := t.needs order
  if rest.contains "read" then
    for (n, e) in unread.reverse do IO.println s!"not read: {n}: {e}"
    return 0
  funs := Tune.touches funs
  -- each function waits for those it calls
  let blank : List Fun := List.replicate funs.size default
  -- A function that calls one after it takes the `:post` of that for granted; if parts of that are then dropped, it is done again.
  let calls := funs.map fun f => (Tune.callees f.body).eraseDups
  let mut took := funs
  let mut first := true
  let mut tasks : Array (Task Fun) := #[]
  let mut redo := funs.map fun _ => true
  let mut more := true
  while more do
    let mut next : Array (Task Fun) := #[]
    for (f, i) in funs.toList.zipIdx do
      if !redo[i]! then next := next.push tasks[i]!; continue
      let cs := calls[i]!.filter (· != i)
      let ts := cs.filterMap fun c => next[c]?.map (·.map fun g => (c, g))
      let later := cs.filterMap fun c => if c < i then none else took[c]?.map fun g => (c, g)
      next := next.push (Task.mapList (fun gs => Tune.tuneFun ((gs ++ later).foldl (fun P (c, g) => P.set c g) blank) i f) ts)
    tasks := next
    let now := tasks.map (·.get)
    let less := (now.zip took).map fun (a, b) => (conj a.post).length != (conj b.post).length
    -- the first time the functions before are not in question: what they promise was known
    redo := calls.zipIdx.map fun (cs, i) => cs.any fun c => less[c]! && (c > i || !first)
    first := false
    more := redo.contains true
    took := now
  if rest.contains "times" then
    for (k, i) in tasks.zipIdx do
      let a ← IO.monoMsNow
      let g := k.get
      if g.arity > 100000 then IO.println "?"
      let b ← IO.monoMsNow
      if b - a > 200 then IO.println s!"{b - a} ms {order[i / 2]!} {i % 2}"; (← IO.getStdout).flush
  let P : Prog := (Tune.measures (tasks.map (·.get))).toList
  if rest.contains "show" then
    for (n, i) in order.zipIdx do IO.println s!"{n} {repr P[2*i]!}"
  if !checkProg P then IO.println "the checker says no: nothing is confirmed"; return 2
  if !endsProg P then IO.println "the checker says no: no end is confirmed"; return 2
  -- a function that is called and that the list does not name as compiled
  let mut absent : List String := []
  for (g, i) in P.zipIdx do
    let some n := order[i / 2]? | continue
    let some d := t.fns.get? n | continue
    if d.ok && t.there d (i % 2) then
      for c in Tune.callees g.body do
        let some m := order[c / 2]? | continue
        if ((t.fns.get? m).map fun e => e.ok && !t.there e 0 && !(c % 2 = 1 && t.there e 1)).getD false then absent := s!"{m} {c % 2}" :: absent
  for m in ["main", "kic-main"] do
    if ((t.fns.get? m).map fun e => e.ok && !t.there e 0).getD false then absent := s!"{m} 0" :: absent
  absent := absent.eraseDups
  -- the claims of kic against what is left out in P
  let mut good := 0; let mut bad := 0; let mut lost := 0
  let mut left : Array (Std.HashMap (Char × Nat) Bool) := #[{}, {}]
  for (f, g, i) in funs.toList.zip (P.zipIdx) do
    let some n := order[i / 2]? | continue
    let some d := t.fns.get? n | continue
    let was := count (Tune.claims f.body)
    let now := count (Tune.claims g.body)
    for (x, k) in was.toList do
      -- a call whose `:pre` the core has no words for
      let whole := x.1 == 'v' && t.wholeValues || x.1 != 'p' && x.1 != 'v' || (d.d.each fun s => if s.pos = x.2 then (t.fns.get? s.head).toList else []).all t.fullPre
      left := left.modify (i % 2) (·.insert x (now.getD x 0 = k && whole))
      if !cl.contains (x.1, x.2, i % 2) then cl := cl.insert (x.1, x.2, i % 2) true
  let line (p : Nat) : Nat := (bytes.extract 0 p).foldl (fun n c => if c = 10 then n + 1 else n) 1
  let said (p : Nat) : String := ((String.fromUTF8? (bytes.extract p (min bytes.size (p + 90)))).getD "").takeWhile (· != '\n') |>.toString
  let quiet := rest.contains "sums"
  for ((k, p, c), o) in cl.toList.mergeSort (fun a b => a.1.2.1 ≤ b.1.2.1) do
    if o then
      match (left[c]!).get? (k, p) with
      | some true =>
        good := good + 1
        if rest.contains "good" then IO.println s!"good {k} {p} {c}"
      | r =>
        if r.isNone then lost := lost + 1
        bad := bad + 1
        if !quiet then IO.println s!"{if r.isNone then "not reached" else "unconfirmed"} {k} copy {c} line {line p}  {said p}"
  -- the functions whose `:eff` has no `div`
  let mut ended := 0; let mut endless : List String := []
  for (g, i) in P.zipIdx do
    let some n := order[i / 2]? | continue
    let some d := t.fns.get? n | continue
    if d.d.head = "defn" && !d.d.expands && t.there d (i % 2) then
      if ((d.d.field ":eff").map fun e => !e.words.contains "div").getD false then
        if g.dec.isSome then ended := ended + 1 else endless := s!"{n} copy {i % 2} line {line d.d.pos}" :: endless
  if !quiet then for n in endless.reverse do IO.println s!"not shown to end: {n}"
  for (n, e) in unread.reverse do IO.println s!"not read: {n}: {e}"
  for n in absent do IO.println s!"called, but not in the list: {n}"
  IO.println s!"confirmed {good} of {good + bad}, not reached {lost}, functions not read {unread.length} of {order.length}"
  IO.println s!"shown to end {ended} of {ended + endless.length} functions without div"
  return if bad = 0 && unread.isEmpty && absent.isEmpty then 0 else 1
