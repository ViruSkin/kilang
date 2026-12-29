import Ki.Code.Heap
/-!
Going through a list of instructions step by step (`walk`), and lists made of parts: what a part does alone it does in the whole (`Go.within`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-- The program is stopped here: `exit`, or an instruction that no processor runs. -/
def halted : Nat := 1000001
def State.halt (s : State) : State := { s with pc := 1000001 }
/-- A load of 8 bytes; a jump that asks a register, for the machines without flags. -/
def State.load (s : State) (n d : Nat) (a : W) : State := s.keep n d (wd s.mem a)
def State.on (s : State) (n t : Nat) (c : Bool) : State := { s with pc := if c then t else s.pc + n }

/-- Were the two compared last the same? The zeros before the first one of x. -/
def State.equal (s : State) : Bool := match s.fl with | some (a, b) => a == b | none => false
def clz (x : W) : W := if x = 0 then 64 else BitVec.ofNat 64 (63 - Nat.log2 x.toNat)

/-- One byte; and n bytes from s to d, one by one, the first first (`rep movsb`, and the loops of the other machines). -/
def st1 (m : Bytes) (a : W) (x : BitVec 8) : Bytes := fun q => if q = a then x else m q
def copyN (m : Bytes) (d s : W) : Nat → Bytes
  | 0 => m
  | n + 1 => copyN (st1 m d (m s)) (d + 1) (s + 1) n
def State.store1 (s : State) (n : Nat) (a : W) (x : BitVec 8) : State := { s with pc := s.pc + n, mem := st1 s.mem a x }
def State.movs (s : State) (n : Nat) : State :=
  { s with pc := s.pc + n, r := put (put (put s.r 7 (s.r 7 + s.r 1)) 6 (s.r 6 + s.r 1)) 1 0, mem := copyN s.mem (s.r 7) (s.r 6) (s.r 1).toNat }

theorem Go.next {c : Code} {s t s' : State} {f : Step} (h : c.at s.pc = some f) (e : f s = s') (g : Go c s' t) : Go c s t := .step h (e ▸ g)

/-- The run through c from s on ends at e with what P says of o, or, if o is none, the program is stopped. -/
def Does {α} (c : Code) (s : State) (e : Nat) (o : Option α) (P : α → State → Prop) : Prop :=
  ∃ u, Go c s u ∧ match o with | some x => u.pc = e ∧ P x u | none => u.pc = halted

/-- All registers but those of L are as they were. -/
def Keeps (L : List Nat) (s u : State) : Prop := ∀ q, q ∉ L → u.r q = s.r q
theorem Keeps.trans {L : List Nat} {s t u : State} (h : Keeps L s t) (g : Keeps L t u) : Keeps L s u := fun q hq => (g q hq).trans (h q hq)
theorem Keeps.mono {L M : List Nat} {s u : State} (h : Keeps L s u) (i : ∀ q ∈ L, q ∈ M) : Keeps M s u := fun q hq => h q fun hl => hq (i q hl)

/-- The run comes to e, with what P says there. -/
def Reach (c : Code) (s : State) (e : Nat) (P : State → Prop) : Prop := ∃ u, Go c s u ∧ u.pc = e ∧ P u
theorem Reach.trans {c : Code} {s : State} {e e' : Nat} {P Q : State → Prop} (h : Reach c s e P) (g : ∀ u, u.pc = e → P u → Reach c u e' Q) : Reach c s e' Q :=
  let ⟨u, a, b, d⟩ := h
  let ⟨w, a', b', d'⟩ := g u b d
  ⟨w, a.trans a', b', d'⟩
theorem Reach.does {α} {c : Code} {s : State} {e e' : Nat} {P : State → Prop} {o : Option α} {Q : α → State → Prop} (h : Reach c s e P) (g : ∀ u, u.pc = e → P u → Does c u e' o Q) : Does c s e' o Q :=
  let ⟨u, a, b, d⟩ := h
  let ⟨w, a', b'⟩ := g u b d
  ⟨w, a.trans a', b'⟩

syntax "walks" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| walks [$ls,*]) => `(tactic| simp (disch := first | assumption | decide) only [State.keep, State.set, State.cmp, State.jump, State.halt, State.load, State.on, State.equal, State.store8, State.store1, State.movs,
      ↓put_same, ↓put_other, Nat.reduceAdd, ite_true, ite_false, ↓reduceIte, beq_iff_eq, bne_iff_ne, ne_eq, not_true, not_false_eq_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.not_eq_true', $ls,*])
/-- Goes on as long as the next instruction is known; the facts given decide the jumps. -/
syntax "walk" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| walk [$ls,*]) => `(tactic| (repeat (refine Go.next rfl (by walks [$ls,*]; rfl) ?_)); exact .refl _)
/-- A run that is known from its facts: at its end `rfl` shows what the registers hold and the memory. -/
syntax "run" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| run [$ls,*]) => `(tactic| (refine ⟨?_, ?g, ?p⟩; case g => walk [$ls,*]))
/-- What the registers hold that the run left alone. -/
macro "rest" : tactic => `(tactic| (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp only [put, hq, ite_false]))

/-! Logarithms, as `bsr` and `clz` give them. -/
theorem log_lt (x : W) : Nat.log2 x.toNat < 64 := by
  by_cases h : x.toNat = 0
  · rw [h]; decide
  · exact (Nat.log2_lt h).2 x.isLt
theorem inc_low (L : Nat) (h : L < 64) : wide (low (BitVec.ofNat 64 L) + 1) = BitVec.ofNat 64 (L + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [wide, low]; omega
theorem low_small (e : Nat) (h : e < 65) : wide (low (BitVec.ofNat 64 e)) = BitVec.ofNat 64 e := by
  apply BitVec.eq_of_toNat_eq; simp [wide, low]; omega
theorem mod_small (e : Nat) (h : e < 64) : (BitVec.ofNat 64 e).toNat % 64 = e := by simp; omega
theorem ult_small (a e : Nat) (ha : a < 65) (h : e < 65) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 e) = decide (a < e) := ult_ofNat (by omega) (by omega)
theorem clz_log (x : W) (h : x ≠ 0) : 64 - clz x = BitVec.ofNat 64 (Nat.log2 x.toNat + 1) := by
  have := log_lt x
  rw [clz, ite_eq_right h]; bv_omega

theorem low_byte (x : BitVec 8) : (x.setWidth 64).setWidth 8 = x := by simp

/-! ### Parts -/

/-- The part c, moved p bytes on. -/
def Code.move (p : Nat) (c : Code) : Code := c.map fun x => (p + x.1, x.2.1, fun s =>
  let u := x.2.2 { s with pc := s.pc - p }
  { u with pc := if 1000000 ≤ u.pc then u.pc else u.pc + p })
def State.up (p : Nat) (s : State) : State := { s with pc := if 1000000 ≤ s.pc then s.pc else s.pc + p }

theorem at_none {a : Code} {p q : Nat} (h : (a.all fun x => Nat.blt x.1 p) = true) (hq : p ≤ q) : (a.find? fun x => Nat.beq x.1 q) = none := by
  rw [List.find?_eq_none]
  intro x hx
  have := List.all_eq_true.1 h x hx
  simp only [Nat.blt_eq] at this
  simp only [Nat.beq_eq]; omega
theorem at_move (p : Nat) (c : Code) (q : Nat) : ((c.move p).find? fun x => Nat.beq x.1 (q + p)) = ((c.find? fun x => Nat.beq x.1 q).map fun x => (p + x.1, x.2.1, fun s =>
    let u := x.2.2 { s with pc := s.pc - p }
    { u with pc := if 1000000 ≤ u.pc then u.pc else u.pc + p })) := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    simp only [Code.move, List.map_cons, List.find?_cons] at ih ⊢
    have : Nat.beq (p + x.1) (q + p) = Nat.beq x.1 q := by
      rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]; omega
    rw [this]
    split
    · rfl
    · exact ih

/-- What a part does alone it does in the whole, p bytes on. -/
theorem Go.within {a c b : Code} {p : Nat} (ha : (a.all fun x => Nat.blt x.1 p) = true) (hc : (c.all fun x => Nat.blt x.1 1000000) = true) :
    ∀ {s t : State}, Go c s t → Go (a ++ (c.move p ++ b)) (s.up p) (t.up p) := by
  intro s t ⟨n, h⟩
  induction n generalizing s with
  | zero => subst h; exact .refl _
  | succ n ih =>
    simp only [run] at h
    cases hf : c.at s.pc with
    | none => rw [hf] at h; subst h; exact .refl _
    | some f =>
      rw [hf] at h
      simp only [Code.at, Option.map_eq_some_iff] at hf
      obtain ⟨⟨q, b', f'⟩, h1, h2⟩ := hf
      simp only at h2; subst h2
      have m := List.mem_of_find?_eq_some h1
      have e := List.find?_some h1
      simp only [Nat.beq_eq] at e
      have lt := List.all_eq_true.1 hc _ m
      simp only [Nat.blt_eq] at lt
      have hp : (s.up p).pc = s.pc + p := by simp only [State.up, show ¬ 1000000 ≤ s.pc by omega, ite_false]
      refine Go.step (f := fun s => let u := f' { s with pc := s.pc - p }; { u with pc := if 1000000 ≤ u.pc then u.pc else u.pc + p }) ?_ ?_
      · rw [hp]
        simp only [Code.at, List.find?_append, at_none ha (show p ≤ s.pc + p by omega), Option.none_or, at_move, h1, Option.map_some, Option.some_or]
      · have : f' { s.up p with pc := (s.up p).pc - p } = f' s := by
          rw [hp, Nat.add_sub_cancel]; rfl
        simp only [this]
        exact ih h

/-- The end of a part, and then of what follows. -/
theorem Does.within {α} {a c b w : Code} {s : State} {e p p' : Nat} {o : Option α} {P : α → State → Prop} (D : Does c { s with pc := 0 } e o P) (hw : w = a ++ (c.move p ++ b))
    (ha : (a.all fun x => Nat.blt x.1 p) = true) (hc : (c.all fun x => Nat.blt x.1 1000000) = true) (hs : s.pc = p) (he : e < 1000000) (hp : p' = e + p) :
    Does w s p' o fun x u => P x { u with pc := e } := by
  obtain ⟨u, g, h⟩ := D
  have g' := g.within (a := a) (b := b) (p := p) ha hc
  have : State.up p { s with pc := 0 } = s := by
    obtain ⟨pc, r, v, fl, m⟩ := s; simp only at hs; subst hs; simp [State.up]
  rw [this, ← hw] at g'
  refine ⟨_, g', ?_⟩
  cases o with
  | none => simp only at h ⊢; simp only [State.up, h]; rfl
  | some x =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨pc, r, v, fl, m⟩ := u
    simp only at h1; subst h1
    refine ⟨by simp only [State.up, show ¬ 1000000 ≤ pc by omega, ite_false, hp], h2⟩

/-- The first part, up to its end. -/
theorem Go.left {c b : Code} : ∀ {s t : State}, Go c s t → Go (c ++ b) s t := by
  intro s t ⟨n, h⟩
  induction n generalizing s with
  | zero => subst h; exact .refl _
  | succ n ih =>
    simp only [run] at h
    cases hf : c.at s.pc with
    | none => rw [hf] at h; subst h; exact .refl _
    | some f =>
      rw [hf] at h
      refine Go.step (f := f) ?_ (ih h)
      simp only [Code.at, Option.map_eq_some_iff] at hf ⊢
      obtain ⟨x, h1, h2⟩ := hf
      exact ⟨x, by rw [List.find?_append, h1, Option.some_or], h2⟩
theorem Reach.left {c b w : Code} {s : State} {e : Nat} {P : State → Prop} (h : Reach c s e P) (hw : w = c ++ b) : Reach w s e P :=
  let ⟨u, g, h⟩ := h
  ⟨u, hw ▸ g.left, h⟩
theorem Does.left {α} {c b w : Code} {s : State} {e : Nat} {o : Option α} {P : α → State → Prop} (h : Does c s e o P) (hw : w = c ++ b) : Does w s e o P :=
  let ⟨u, g, h⟩ := h
  ⟨u, hw ▸ g.left, h⟩
theorem Reach.within {a c b w : Code} {s : State} {e p p' : Nat} {P : State → Prop} (D : Reach c { s with pc := 0 } e P) (hw : w = a ++ (c.move p ++ b))
    (ha : (a.all fun x => Nat.blt x.1 p) = true) (hc : (c.all fun x => Nat.blt x.1 1000000) = true) (hs : s.pc = p) (he : e < 1000000) (hp : p' = e + p := by rfl) :
    Reach w s p' fun u => P { u with pc := e } := by
  obtain ⟨u, g, h1, h2⟩ := D
  obtain ⟨u', g', h'⟩ := Does.within (o := some ()) (P := fun _ => P) ⟨u, g, h1, h2⟩ hw ha hc hs he hp
  exact ⟨u', g', h'⟩

/-- One after another; the second begins with what the first gave. -/
theorem Does.seq {α β} {c : Code} {s : State} {e e' : Nat} {o : Option α} {P : α → State → Prop} {f : α → Option β} {Q : β → State → Prop} (h : Does c s e o P)
    (g : ∀ x u, o = some x → u.pc = e → P x u → Does c u e' (f x) Q) : Does c s e' (o.bind f) Q := by
  obtain ⟨u, a, b⟩ := h
  cases o with
  | none => exact ⟨u, a, b⟩
  | some x =>
    obtain ⟨w, a', b'⟩ := g x u rfl b.1 b.2
    exact ⟨w, a.trans a', b'⟩
theorem Does.thenReach {α β} {c : Code} {s : State} {e e' : Nat} {o : Option α} {P : α → State → Prop} {f : α → β} {Q : β → State → Prop} (h : Does c s e o P)
    (g : ∀ x u, o = some x → u.pc = e → P x u → Reach c u e' (Q (f x))) : Does c s e' (o.map f) Q := by
  obtain ⟨u, a, b⟩ := h
  cases o with
  | none => exact ⟨u, a, b⟩
  | some x =>
    obtain ⟨w, a', b', d⟩ := g x u rfl b.1 b.2
    exact ⟨w, a.trans a', b', d⟩

/-- `fit`, when n is at least 1. -/
def fits (q s : W) : Option (W × W) :=
  if q >>> 37 = 0 then
    if (1024 : W).ult (q * s + 8) then
      if 43 < Nat.log2 (q * s + 8 - 1).toNat + 1 then none
      else some ((1 : W) <<< (Nat.log2 (q * s + 8 - 1).toNat + 1), BitVec.ofNat 64 (8 * (Nat.log2 (q * s + 8 - 1).toNat + 1) + 576))
    else some ((q * s + 8 + 15) &&& 0xfffffffffffffff0, ((q * s + 8 + 15) &&& 0xfffffffffffffff0) >>> 1 + 144)
  else none
theorem fit_eq (n s : W) : fit n s = fits (if n = 0 then 1 else n) s := rfl

/-- What `arr-fill` does: the elements after number i of the array a, each of s bytes, become copies of it. -/
def fillArr (m : Bytes) (a i s : W) : Bytes :=
  if i.ult (wd m a) then copyN m (a + i * s + 8 + s) (a + i * s + 8) ((wd m a - 1 - i) * s).toNat else m

/-- What `arr-grow` does to the array whose address is the word at p: it is to have n elements of s bytes. The answer is 0 if it has them, else 1 and how many it had. It stays where it
is if its cell has the size for n; else it is copied into a new cell, whose address goes to p, and the old cell is given back. `again`: the address is read from p once more at the end. -/
def growArr (again : Bool) (t : W) (m : Bytes) (p n s : W) : Option (W × Bytes) :=
  let a := wd m p
  let o := wd m a
  if o.ult n then
    (fit o s).bind fun x => (fit n s).bind fun y =>
      if x.2 = y.2 then some (o + 1, st8 m a n)
      else (take t m y.1 y.2).bind fun z =>
        let m3 := give t (st8 (copyN z.2 z.1 a (o * s + 8).toNat) p z.1) a x.2
        some (o + 1, st8 m3 (if again then wd m3 p else z.1) n)
  else some (0, m)

theorem Does.of_reach {α} {c : Code} {s : State} {e : Nat} {x : α} {P : α → State → Prop} (h : Reach c s e (P x)) : Does c s e (some x) P := h

end Ki.Vec
