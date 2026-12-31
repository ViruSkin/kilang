import Ki.Own.Read
import Ki.Join.Machine
/-!
  Which functions `joined` speaks of: the pairs that `ki-check code FILE TEXT LIST` finds to agree. What is guessed here (the layouts, which function is whose
fellow) needs no trust: the last word is that of `agree`, over all the pairs together and the very functions that `checkCode` confirmed.
-/
namespace Ki.Join.Tool
open Ki.Read (S)

def upTo (n k : Nat) := (n + k - 1) / k * k

/-- Size and alignment. -/
partial def size (D : Own.Decls) : Own.T → Nat × Nat
  | .num w _ => (w / 8, w / 8) | .bool => (1, 1) | .unit => (0, 1) | .float w => (w / 8, w / 8)
  | .data k _ => Id.run do
    let vs := D.datas.getD k #[]
    if vs.size = 1 then
      let (e, al) := (vs.getD 0 []).foldl (fun (o, al) t => let (s, a) := size D t; (upTo o a + s, max al a)) (0, 1)
      return (max 1 (upTo e al), al)
    let al := vs.foldl (fun al ts => ts.foldl (fun al t => max al (size D t).2) al) 4
    let e := vs.foldl (fun m ts => max m (upTo (ts.foldl (fun o t => let (s, a) := size D t; upTo o a + s) (upTo 4 al)) al)) 4
    return (max 1 (upTo e al), al)
  | _ => (8, 8)

def lays (D : Own.Decls) : Lays := (Array.range D.datas.size).map fun k =>
  let vs := D.datas.getD k #[]
  { size := (size D (.data k [])).1,
    parts := if vs.size != 1 then [] else ((vs.getD 0 []).foldl (fun (r, o) t => let (s, a) := size D t; let o := upTo o a; ((shape t, o) :: r, o + s)) ([], 0)).1.reverse }

def deep : Nat := 100000

/-- names: of the functions of the code in their order, the name in the text, the number of the copy and the name in the file. How many are joined, of how many, and which are not. S: do these bytes lie, as a string, at this address of the file? -/
def joined (forms : List S) (names : List (String × Nat × String)) (Q : List Code.Fun) (S : Nat → List UInt8 → Bool) : Nat × Nat × List String := Id.run do
  let (P, raws, _, st, _) := Own.Read.program forms
  let Λ := lays P.D
  let mut nums : Std.HashMap String Nat := {}
  for (r, k) in raws.toList.zipIdx do nums := nums.insert (r.src.show st) k
  let mut all : List ((Nat × Nat × List Sh × Sh × Nat) × String) := []
  for ((n, inst, sym), i) in names.zipIdx do
    if inst = 0 then
      if let some k := nums.get? n then
        if let some f := P.fns[k]? then
          let out := shape f.sig.out
          all := ((k, i, f.sig.ps.map shape, out, (Q.getD i default).outs.length - out.words), sym) :: all
  let mut F := all.reverse
  let mut again := true
  while again do
    let ps := F.map (·.1)
    let F' := F.filter fun (p, _) => agree1 Λ S ps deep P Q p
    again := F'.length != F.length
    F := F'
  -- the word of the theorem
  if !(P.check && agree Λ S (F.map (·.1)) deep P Q) then F := []
  let yes : Std.HashSet String := Std.HashSet.ofList (F.map (·.2))
  return (F.length, names.length, (names.map (·.2.2)).filter (!yes.contains ·))

end Ki.Join.Tool
