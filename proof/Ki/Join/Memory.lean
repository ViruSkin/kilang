import Ki.Join.Words
import Ki.Code.Threads
import Ki.Own.Ops
import Ki.Own.Mix
/-!
# Cells and bytes

Where a cell of the one reading lies among the bytes of the other (`Map`), which word stands for which value (`Enc`), and what it is that memory says the
same in both (`Rep`). Then: a store of a number at a place changes in the bytes what it changes in the cells (`Rep.put`).
-/
namespace Ki.Join
open Ki.Own (T V Step E St Cell)
open Ki.Code (W Mem Stack ld st)

/-- Where a cell lies: its first byte, what it holds, and, of an array, how many elements; ro: nothing is written there (the text of a string). -/
structure Loc where
  base : Nat
  sh : Sh
  cnt : Nat
  ro : Bool := false

def Loc.size (Λ : Lays) (l : Loc) : Nat := match l.sh with | .arr t => 8 + l.cnt * t.size Λ | t => t.size Λ
/-- Where the cells lie that the run has made so far, also those that are there no more. It only grows. -/
abbrev Map := Nat → Option Loc
def Grow (L L' : Map) : Prop := ∀ c l, L c = some l → L' c = some l
theorem Grow.refl {L : Map} : Grow L L := fun _ _ h => h
theorem Grow.trans {L L1 L2 : Map} (a : Grow L L1) (b : Grow L1 L2) : Grow L L2 := fun c l h => b c l (a c l h)

/-- What the program finds around it: the stack of the machine, the addresses at which it may write (besides), and where strings lie. -/
structure Site where
  k : Stack
  A : Nat → Prop
  S : Nat → List UInt8 → Bool

/-- The strings lie within the addresses there are, off the stack, and where nothing is written. -/
def Site.Ok (Z : Site) : Prop := ∀ a bs, Z.S a bs = true → a + (8 + bs.length) ≤ 2 ^ 64 ∧ ∀ i < 8 + bs.length, ¬ Z.A (a + i) ∧ ¬ (Z.k.lim ≤ a + i + Code.guard ∧ a + i < Z.k.top)

/-- An array has elements as far as its length. -/
def Loc.has (l : Loc) : List Step → Prop | .elem i :: _ => i < l.cnt | _ => True
/-- The way p leads from the start of the cell to a t, o bytes on. -/
def Loc.leads (Λ : Lays) (l : Loc) (p : List Step) (t : Sh) (o : Nat) : Prop := way Λ l.sh p = some (t, o) ∧ l.has p

/-- The word x stands for the value v, one of shape t. A pointer: the place it leads to is, or was, at that address. -/
def Enc (Λ : Lays) (L : Map) (t : Sh) (v : V) (x : W) : Prop := match t with
  | .num w s => ∃ n, v = .int n ∧ Own.inRange w s n = true ∧ x = BitVec.ofInt 64 n
  | .bool => ∃ b, v = .bit b ∧ x = if b then 1 else 0
  | .ptr w t => ∃ c p l o, v = .ptr c p ∧ L c = some l ∧ l.leads Λ p t o ∧ x = BitVec.ofNat 64 (l.base + o) ∧ (w = true → l.ro = false)
  | .unit => v = .unit
  | _ => True

theorem Enc.grow {Λ : Lays} {L L' : Map} (g : Grow L L') {t : Sh} {v : V} {x : W} (h : Enc Λ L t v x) : Enc Λ L' t v x := by
  cases t <;> first | exact h | (obtain ⟨c, p, l, o, a, b, r⟩ := h; exact ⟨c, p, l, o, a, g _ _ b, r⟩)
theorem Enc.weak {Λ : Lays} {L : Map} {t : Sh} {v : V} {x : W} (u : Bool) (h : Enc Λ L t v x) : Enc Λ L (t.weak u) v x := by
  cases t <;> first | exact h | (obtain ⟨c, p, l, o, a, b, r, e, f⟩ := h; exact ⟨c, p, l, o, a, b, r, e, fun g => f (by simp only [Bool.and_eq_true] at g; exact g.1)⟩)

/-- The bytes from a on say the value v, one of shape t: a number, a truth, a pointer; of an array this is its length. -/
def Lies (Λ : Lays) (L : Map) (m : Mem) (a : Nat) (cnt : Nat) (t : Sh) (v : V) : Prop :=
  (∀ u, t.ty = some u → Enc Λ L t v (u.canon (ld m (BitVec.ofNat 64 a) u.bytes)) ∧ (u.top = 0 → (ld m (BitVec.ofNat 64 a) 1).toNat < 2)) ∧
  (t.isArr = true → ∃ vs, v = .arr vs ∧ vs.length = cnt ∧ ld m (BitVec.ofNat 64 a) 8 = BitVec.ofNat 64 cnt)

theorem Lies.grow {Λ : Lays} {L L' : Map} (g : Grow L L') {m : Mem} {a n : Nat} {t : Sh} {v : V} (h : Lies Λ L m a n t v) : Lies Λ L' m a n t v :=
  ⟨fun u e => ⟨(h.1 u e).1.grow g, (h.1 u e).2⟩, h.2⟩

/-- What is in cell c; `none`: it is not there, or no more. -/
def cont (mem : List Cell) (c : Nat) : Option V := (mem[c]?).bind (·.v)

/-- Memory says what the cells say. Of the cells of the map that are still there: each lies apart from the others, and its bytes say what it holds. What is asked of the
address of a cell is asked for good. d: so many regions are open. -/
structure Rep (Λ : Lays) (Z : Site) (L : Map) (d : Nat) (mem : List Cell) (m : Mem) : Prop where
  homes : ∀ (c : Nat) k, mem[c]? = some k → k.v.isSome → k.home ≤ d
  here : ∀ c l, L c = some l → c < mem.length
  cnt : ∀ c l, L c = some l → l.cnt < 2 ^ 64
  top : ∀ c l, L c = some l → l.base + l.size Λ ≤ 2 ^ 64
  off : ∀ c l, L c = some l → ∀ i < l.size Λ, ¬ (Z.k.lim ≤ l.base + i + Code.guard ∧ l.base + i < Z.k.top)
  area : ∀ c l, L c = some l → l.ro = false → ∀ i < l.size Λ, Z.A (l.base + i)
  apart : ∀ c c' l l', L c = some l → L c' = some l' → c ≠ c' → (cont mem c).isSome → (cont mem c').isSome → l.ro = false → 0 < l.size Λ → 0 < l'.size Λ →
    l.base + l.size Λ ≤ l'.base ∨ l'.base + l'.size Λ ≤ l.base
  says : ∀ c l v, L c = some l → cont mem c = some v → ∀ p u o, l.leads Λ p u o → ∃ x, v.at p = some x ∧ Lies Λ L m (l.base + o) l.cnt u x
  text : ∀ a bs, Z.S a bs = true → ld m (BitVec.ofNat 64 a) 8 = BitVec.ofNat 64 bs.length ∧ ∀ i b, bs[i]? = some b → (m (BitVec.ofNat 64 (a + 8 + i))).toNat = b.toNat

/-- What a run may do: no byte changes outside the addresses it may write at; the cells that are there stay there, and the pointers in them are as they were; and no cell is
made that belongs to a region other than those of the cells before. -/
structure Moves (Λ : Lays) (Z : Site) (L : Map) (mem mem' : List Cell) (m m' : Mem) : Prop where
  io : m'.io = m.io
  keep : ∀ (c : Nat) k, mem[c]? = some k → k.v.isSome → ∃ k', mem'[c]? = some k' ∧ k'.v.isSome ∧ k'.home = k.home
  homes : ∀ d, (∀ (c : Nat) k, mem[c]? = some k → k.v.isSome → k.home ≤ d) → ∀ (c : Nat) k, mem'[c]? = some k → k.v.isSome → k.home ≤ d
  out : ∀ x : W, ¬ Z.A x.toNat → m' x = m x
  ptr : ∀ c l p w u o, L c = some l → (cont mem c).isSome → l.leads Λ p (.ptr w u) o → ld m' (BitVec.ofNat 64 (l.base + o)) 8 = ld m (BitVec.ofNat 64 (l.base + o)) 8

theorem cont_some {mem : List Cell} {c : Nat} : (cont mem c).isSome ↔ ∃ k, mem[c]? = some k ∧ k.v.isSome := by
  unfold cont; cases mem[c]? <;> simp
theorem Moves.live {Λ : Lays} {Z : Site} {L : Map} {mem mem' : List Cell} {m m' : Mem} (M : Moves Λ Z L mem mem' m m') {c : Nat} (h : (cont mem c).isSome) : (cont mem' c).isSome := by
  obtain ⟨k, a, b⟩ := cont_some.1 h
  obtain ⟨k', a, b, _⟩ := M.keep c k a b
  exact cont_some.2 ⟨k', a, b⟩
theorem Moves.refl {Λ : Lays} {Z : Site} {L : Map} {mem : List Cell} {m : Mem} : Moves Λ Z L mem mem m m := ⟨rfl, fun _ k a b => ⟨k, a, b, rfl⟩, fun _ h => h, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
theorem Moves.trans {Λ : Lays} {Z : Site} {L L1 : Map} {mem mem1 mem2 : List Cell} {m1 m2 m3 : Mem} (a : Moves Λ Z L mem mem1 m1 m2) (g : Grow L L1) (b : Moves Λ Z L1 mem1 mem2 m2 m3) : Moves Λ Z L mem mem2 m1 m3 :=
  ⟨b.io.trans a.io, fun c k e h => by
      obtain ⟨k1, e1, h1, r1⟩ := a.keep c k e h
      obtain ⟨k2, e2, h2, r2⟩ := b.keep c k1 e1 h1
      exact ⟨k2, e2, h2, r2.trans r1⟩, fun d h => b.homes d (a.homes d h),
    fun x h => (b.out x h).trans (a.out x h), fun c l p w u o h e q => (b.ptr c l p w u o (g _ _ h) (a.live e) q).trans (a.ptr c l p w u o h e q)⟩

/-- A region ends: nothing happens to the bytes. -/
theorem Rep.leave {Λ : Lays} {Z : Site} {L : Map} {d : Nat} {s : St} {m : Mem} (R : Rep Λ Z L (d + 1) s.mem m) : Rep Λ Z L d (s.leave (d + 1)).mem m := by
  have sub : ∀ (c : Nat) k, (s.leave (d + 1)).mem[c]? = some k → k.v.isSome → s.mem[c]? = some k ∧ k.home ≤ d := by
    intro c k e h
    simp only [St.leave, List.getElem?_map] at e
    obtain ⟨k0, a, b⟩ := Option.map_eq_some_iff.1 e
    split at b
    · subst b; simp at h
    · subst b; exact ⟨a, by omega⟩
  have sub' : ∀ c v, cont (s.leave (d + 1)).mem c = some v → cont s.mem c = some v := by
    intro c v h
    obtain ⟨k, a, b⟩ := Option.bind_eq_some_iff.1 h
    have := sub c k a (by rw [b]; rfl)
    simp [cont, this.1, b]
  have subs : ∀ c, (cont (s.leave (d + 1)).mem c).isSome → (cont s.mem c).isSome := fun c h => by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h; rw [sub' c v e]; rfl
  exact ⟨fun c k e h => (sub c k e h).2, fun c l h => by simpa [St.leave] using R.here c l h, R.cnt, R.top, R.off, R.area,
    fun c c' l l' a b e h h' => R.apart c c' l l' a b e (subs _ h) (subs _ h'), fun c l v a b => R.says c l v a (sub' c v b), R.text⟩
theorem Rep.up {Λ : Lays} {Z : Site} {L : Map} {d : Nat} {mem : List Cell} {m : Mem} (R : Rep Λ Z L d mem m) : Rep Λ Z L (d + 1) mem m :=
  { R with homes := fun c k a b => Nat.le_succ_of_le (R.homes c k a b) }
/-- What was there before it began is there still. -/
theorem Moves.leave {Λ : Lays} {Z : Site} {L : Map} {d : Nat} {mem : List Cell} {s : St} {m m' : Mem} (H : ∀ (c : Nat) k, mem[c]? = some k → k.v.isSome → k.home ≤ d) (M : Moves Λ Z L mem s.mem m m') :
    Moves Λ Z L mem (s.leave (d + 1)).mem m m' :=
  ⟨M.io, fun c k a b => by
      obtain ⟨k', e, f, g⟩ := M.keep c k a b
      have := H c k a b
      refine ⟨k', ?_, f, g⟩
      simp only [St.leave, List.getElem?_map, e, Option.map_some]
      rw [ite_eq_right (by omega)], fun e h c k a b => by
      simp only [St.leave, List.getElem?_map] at a
      obtain ⟨k0, a1, a'⟩ := Option.map_eq_some_iff.1 a
      split at a'
      · subst a'; simp at b
      · subst a'; exact M.homes e h c k0 a1 b, M.out, M.ptr⟩

/-! ### Ways -/

def Fits (Λ : Lays) : Prop := ∀ (k : Nat) (l : Lay), Λ[k]? = some l → l.fits Λ 0 l.parts = true

theorem layOk_fits {D : Own.Decls} {Λ : Lays} (h : layOk D Λ = true) : Fits Λ := by
  intro k l hl
  simp only [layOk, List.all_eq_true, List.mem_range] at h
  have hk : k < Λ.size := (Array.getElem?_eq_some_iff.1 hl).1
  have := h k hk
  rw [hl] at this
  simp only [Bool.and_eq_true] at this
  exact this.1

theorem fits_ge {Λ : Lays} {l : Lay} : ∀ {ps : List (Sh × Nat)} {a : Nat}, l.fits Λ a ps = true → a ≤ l.size ∧ ∀ (i : Nat) (t : Sh) (o : Nat), ps[i]? = some (t, o) → a ≤ o ∧ o + t.size Λ ≤ l.size
  | [], a, h => by simp [Lay.fits] at h; exact ⟨h, by simp⟩
  | (t, o) :: r, a, h => by
    simp only [Lay.fits, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := fits_ge h.2
    refine ⟨by omega, fun i t' o' e => ?_⟩
    cases i with
    | zero => simp at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨h.1, h1⟩
    | succ i => simp at e; have := h2 i t' o' e; omega

theorem fits_apart {Λ : Lays} {l : Lay} : ∀ {ps : List (Sh × Nat)} {a : Nat}, l.fits Λ a ps = true →
    ∀ (i j : Nat) (t : Sh) (o : Nat) (t' : Sh) (o' : Nat), i < j → ps[i]? = some (t, o) → ps[j]? = some (t', o') → o + t.size Λ ≤ o'
  | [], _, _ => by simp
  | (t0, o0) :: r, a, h => by
    simp only [Lay.fits, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i j t o t' o' hij hi hj
    cases j with
    | zero => omega
    | succ j =>
      simp at hj
      cases i with
      | zero => simp at hi; obtain ⟨rfl, rfl⟩ := hi; exact ((fits_ge h.2).2 j t' o' hj).1
      | succ i => simp at hi; exact fits_apart h.2 i j t o t' o' (by omega) hi hj

theorem way_part {Λ : Lays} {t : Sh} {g i : Nat} {p : List Step} {u : Sh} {o : Nat} (h : way Λ t (.part g i :: p) = some (u, o)) :
    ∃ k l t' q o', t = .data k ∧ g = 0 ∧ Λ[k]? = some l ∧ l.parts[i]? = some (t', q) ∧ t'.isArr = false ∧ way Λ t' p = some (u, o') ∧ o = q + o' := by
  cases t <;> cases g <;> simp only [way] at h <;> try simp at h
  rename_i k
  cases hl : Λ[k]? with
  | none => simp [hl] at h
  | some l =>
    simp only [hl, Option.bind_some] at h
    cases hp : l.parts[i]? with
    | none => simp [hp] at h
    | some x =>
      obtain ⟨t', q⟩ := x
      simp only [hp] at h
      split at h <;> simp at h
      rename_i ha
      obtain ⟨a, b, h1, rfl, rfl⟩ := h
      exact ⟨k, l, t', q, b, rfl, rfl, hl, hp, by simpa using ha, h1, rfl⟩

theorem way_elem {Λ : Lays} {t : Sh} {i : Nat} {p : List Step} {u : Sh} {o : Nat} (h : way Λ t (.elem i :: p) = some (u, o)) :
    ∃ t' o', t = .arr t' ∧ t'.isArr = false ∧ way Λ t' p = some (u, o') ∧ o = 8 + i * t'.size Λ + o' := by
  cases t <;> simp only [way] at h <;> try simp at h
  rename_i t'
  obtain ⟨ha, a, b, h1, rfl, rfl⟩ := h
  exact ⟨t', b, rfl, by simpa using ha, h1, rfl⟩

theorem way_nil {Λ : Lays} {t : Sh} : way Λ t [] = some (t, 0) := by cases t <;> rfl

theorem way_append {Λ : Lays} : ∀ {p q : List Step} {t u v : Sh} {o r : Nat}, way Λ t p = some (u, o) → way Λ u q = some (v, r) → way Λ t (p ++ q) = some (v, o + r)
  | [], q, t, u, v, o, r, h, g => by rw [way_nil] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; simpa using g
  | .part g i :: p, q, t, u, v, o, r, h, h2 => by
    obtain ⟨k, l, t', a, o', rfl, rfl, hl, hp, ha, h1, rfl⟩ := way_part h
    simp [way, hl, hp, ha, way_append h1 h2, Nat.add_assoc]
  | .elem i :: p, q, t, u, v, o, r, h, h2 => by
    obtain ⟨t', o', rfl, ha, h1, rfl⟩ := way_elem h
    simp [way, ha, way_append h1 h2, Nat.add_assoc]

theorem way_split {Λ : Lays} : ∀ {p q : List Step} {t v : Sh} {o : Nat}, way Λ t (p ++ q) = some (v, o) → ∃ u a b, way Λ t p = some (u, a) ∧ way Λ u q = some (v, b) ∧ o = a + b
  | [], q, t, v, o, h => ⟨t, 0, o, way_nil, h, by simp⟩
  | .part g i :: p, q, t, v, o, h => by
    obtain ⟨k, l, t', a, o', rfl, rfl, hl, hp, ha, h1, rfl⟩ := way_part h
    obtain ⟨u, x, y, h2, h3, rfl⟩ := way_split h1
    exact ⟨u, a + x, y, by simp [way, hl, hp, ha, h2], h3, by omega⟩
  | .elem i :: p, q, t, v, o, h => by
    obtain ⟨t', o', rfl, ha, h1, rfl⟩ := way_elem h
    obtain ⟨u, x, y, h2, h3, rfl⟩ := way_split h1
    exact ⟨u, 8 + i * t'.size Λ + x, y, by simp [way, ha, h2], h3, by omega⟩

/-- What a part of a value takes lies within the value. -/
theorem way_in {Λ : Lays} (F : Fits Λ) : ∀ {p : List Step} {t u : Sh} {o : Nat}, t.isArr = false → way Λ t p = some (u, o) → u.isArr = false ∧ o + u.size Λ ≤ t.size Λ
  | [], t, u, o, ha, h => by rw [way_nil] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ha, by omega⟩
  | .part g i :: p, t, u, o, _, h => by
    obtain ⟨k, l, t', a, o', rfl, rfl, hl, hp, ha, h1, rfl⟩ := way_part h
    obtain ⟨h2, h3⟩ := way_in F ha h1
    have := (fits_ge (F k l hl)).2 i t' a hp
    refine ⟨h2, ?_⟩
    have e : Sh.size Λ (.data k) = l.size := by simp [Sh.size, hl]
    omega
  | .elem i :: p, t, u, o, hn, h => by obtain ⟨t', o', rfl, _⟩ := way_elem h; simp [Sh.isArr] at hn

/-- Two parts, neither within the other, lie apart. -/
theorem way_apart {Λ : Lays} (F : Fits Λ) : ∀ {p q : List Step} {t u v : Sh} {o r : Nat}, way Λ t p = some (u, o) → way Λ t q = some (v, r) →
    ¬ p <+: q → ¬ q <+: p → o + u.size Λ ≤ r ∨ r + v.size Λ ≤ o
  | [], q, _, _, _, _, _, _, _, a, _ => absurd List.nil_prefix a
  | _ :: _, [], _, _, _, _, _, _, _, _, b => absurd List.nil_prefix b
  | .part g i :: p, .elem j :: q, t, _, _, _, _, h, h', _, _ => by
    obtain ⟨k, _, _, _, _, rfl, _⟩ := way_part h; obtain ⟨_, _, e, _⟩ := way_elem h'; simp at e
  | .elem j :: q, .part g i :: p, t, _, _, _, _, h, h', _, _ => by
    obtain ⟨k, _, _, _, _, rfl, _⟩ := way_part h'; obtain ⟨_, _, e, _⟩ := way_elem h; simp at e
  | .part g i :: p, .part g' j :: q, t, u, v, o, r, h, h', a, b => by
    obtain ⟨k, l, t1, a1, o1, rfl, rfl, hl, hp, ha, h1, rfl⟩ := way_part h
    obtain ⟨k', l', t2, a2, o2, e, rfl, hl', hp', ha', h2, rfl⟩ := way_part h'
    simp at e; subst e; rw [hl] at hl'; simp at hl'; subst hl'
    have b1 := (way_in F ha h1).2; have b2 := (way_in F ha' h2).2
    rcases Nat.lt_trichotomy i j with c | c | c
    · have := fits_apart (F k l hl) i j _ _ _ _ c hp hp'; omega
    · subst c; rw [hp] at hp'; simp at hp'; obtain ⟨rfl, rfl⟩ := hp'
      have := way_apart F h1 h2 (fun h => a (by simpa using h)) (fun h => b (by simpa using h)); omega
    · have := fits_apart (F k l hl) j i _ _ _ _ c hp' hp; omega
  | .elem i :: p, .elem j :: q, t, u, v, o, r, h, h', a, b => by
    obtain ⟨t1, o1, rfl, ha, h1, rfl⟩ := way_elem h
    obtain ⟨t2, o2, e, ha', h2, rfl⟩ := way_elem h'
    simp at e; subst e
    have b1 := (way_in F ha h1).2; have b2 := (way_in F ha' h2).2
    rcases Nat.lt_trichotomy i j with c | c | c
    · have := Nat.mul_le_mul_right (t1.size Λ) (Nat.succ_le_of_lt c); rw [Nat.succ_mul] at this; omega
    · subst c
      have := way_apart F h1 h2 (fun h => a (by simpa using h)) (fun h => b (by simpa using h)); omega
    · have := Nat.mul_le_mul_right (t1.size Λ) (Nat.succ_le_of_lt c); rw [Nat.succ_mul] at this; omega

/-- A place in a cell lies within the cell. -/
theorem Loc.leads.within {Λ : Lays} (F : Fits Λ) {l : Loc} {p : List Step} {u : Sh} {o : Nat} (h : l.leads Λ p u o) : o + u.size Λ ≤ l.size Λ := by
  obtain ⟨h, g⟩ := h
  cases hs : l.sh.isArr
  · have := (way_in F hs h).2
    unfold Loc.size; split
    · rename_i e; simp [e, Sh.isArr] at hs
    · exact this
  · cases e : l.sh <;> simp [e, Sh.isArr] at hs
    rename_i t
    simp only [Loc.size, e]; rw [e] at h
    match p, h, g with
    | [], h, _ => rw [way_nil] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; simp only [Sh.size]; omega
    | .part _ _ :: _, h, _ => obtain ⟨_, _, _, _, _, e, _⟩ := way_part h; simp at e
    | .elem i :: q, h, g =>
      obtain ⟨t', o', e, ha, h1, rfl⟩ := way_elem h
      simp at e; subst e
      have := (way_in F ha h1).2
      have := Nat.mul_le_mul_right (t.size Λ) (Nat.succ_le_of_lt (show i < l.cnt from g)); rw [Nat.succ_mul] at this; omega

/-- Only a whole cell is an array. -/
theorem Loc.leads.arr {Λ : Lays} (F : Fits Λ) {l : Loc} {p : List Step} {u : Sh} {o : Nat} (h : l.leads Λ p (.arr u) o) : p = [] ∧ o = 0 ∧ l.sh = .arr u := by
  obtain ⟨h, _⟩ := h
  match p, h with
  | [], h => rw [way_nil] at h; simp at h; exact ⟨rfl, h.2.symm, h.1⟩
  | .part _ _ :: _, h => obtain ⟨_, _, _, _, _, _, _, _, _, ha, h1, _⟩ := way_part h; have := (way_in F ha h1).1; simp [Sh.isArr] at this
  | .elem _ :: _, h => obtain ⟨_, _, _, ha, h1, _⟩ := way_elem h; have := (way_in F ha h1).1; simp [Sh.isArr] at this

theorem flat_end {Λ : Lays} {t u : Sh} {s : Step} {p : List Step} {o : Nat} (ht : t.word = true) (h : way Λ t (s :: p) = some (u, o)) : False := by
  cases s
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := way_part h; simp [Sh.word] at ht
  · obtain ⟨_, _, rfl, _⟩ := way_elem h; simp [Sh.word] at ht

theorem ty_word {t : Sh} {u : IntTy} (h : t.ty = some u) : t.word = true := by cases t <;> simp [Sh.ty] at h <;> rfl
theorem ty_size {Λ : Lays} {t : Sh} {u : IntTy} (h : t.ty = some u) : t.size Λ = u.bytes := by
  cases t <;> simp [Sh.ty] at h
  · obtain ⟨hw, rfl⟩ := h
    rcases wide_cases hw with rfl | rfl | rfl | rfl <;> simp [Sh.size, ity, IntTy.bytes]
  · subst h; rfl
  · subst h; rfl
theorem ty_top {t : Sh} {u : IntTy} (h : t.ty = some u) : u.top ≤ 63 := by
  cases t <;> simp [Sh.ty] at h
  · obtain ⟨hw, rfl⟩ := h; exact ity_top hw
  · subst h; decide
  · subst h; decide
theorem ty_bytes {t : Sh} {u : IntTy} (h : t.ty = some u) : 1 ≤ u.bytes ∧ u.bytes ≤ 8 ∧ u.bits ≤ 8 * u.bytes := by
  have := ty_top h; simp only [IntTy.bytes, IntTy.bits]; omega

/-! ### Bytes -/

theorem ofNat_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-- A store leaves what lies apart from it. -/
theorem ld_apart {m : Mem} {a b n n' : Nat} {v : W} (ha : a + n ≤ 2 ^ 64) (hb : b + n' ≤ 2 ^ 64) (h : a + n ≤ b ∨ b + n' ≤ a) :
    ld (st m (BitVec.ofNat 64 a) n v) (BitVec.ofNat 64 b) n' = ld m (BitVec.ofNat 64 b) n' := by
  refine Code.ld_congr fun i hi => Code.st_out fun j hj e => ?_
  rw [ofNat_add, ofNat_add] at e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- What was stored is read again, as far as the type sees it. -/
theorem canon_ld_st {u : IntTy} {m : Mem} {a v : W} (hb : u.bytes ≤ 8) (ht : u.bits ≤ 8 * u.bytes) : u.canon (ld (st m a u.bytes v) a u.bytes) = u.canon v := by
  have low : (ld (st m a u.bytes v) a u.bytes).setWidth (8 * u.bytes) = v.setWidth (8 * u.bytes) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
    rw [Code.ld_bit _ _ _ hb j hj, Code.st_in _ _ _ _ _ hb (by omega)]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    rw [show 8 * (j / 8) + j % 8 = j by omega]; simp [Nat.mod_lt]
  show BitVec.ofInt 64 (u.wrap _) = BitVec.ofInt 64 (u.wrap _)
  refine congrArg _ (Code.wrap_congr u ?_)
  have := congrArg BitVec.toNat low
  simp only [BitVec.toNat_setWidth] at this
  have d : (2 ^ u.bits : Nat) ∣ 2 ^ (8 * u.bytes) := Nat.pow_dvd_pow 2 ht
  have h2 := congrArg (· % 2 ^ u.bits) this
  simp only [Nat.mod_mod_of_dvd _ d] at h2
  have h3 := congrArg (fun n : Nat => (n : Int)) h2
  simpa using h3

theorem ty_canon {Λ : Lays} {L : Map} {t : Sh} {u : IntTy} {v : V} {x : W} (h : t.ty = some u) (e : Enc Λ L t v x) : u.canon x = x := by
  cases t <;> simp [Sh.ty] at h
  · obtain ⟨hw, rfl⟩ := h; obtain ⟨n, rfl, hn, rfl⟩ := e
    refine Code.canon_ofInt _ (ity_top hw) _ (has_iff'.1 ?_); rw [has_eq hw]; exact hn
  · subst h; obtain ⟨b, rfl, rfl⟩ := e; cases b <;> decide
  · subst h; exact Code.canon64 _ _

/-- What a string says is not touched. -/
theorem text_out {S : Nat → List UInt8 → Bool} {Z : Site} {m m' : Mem} (H : Z.Ok) (hS : S = Z.S) (o : ∀ x : W, ¬ Z.A x.toNat → m' x = m x)
    (h : ∀ a bs, S a bs = true → ld m (BitVec.ofNat 64 a) 8 = BitVec.ofNat 64 bs.length ∧ ∀ i b, bs[i]? = some b → (m (BitVec.ofNat 64 (a + 8 + i))).toNat = b.toNat) :
    ∀ a bs, S a bs = true → ld m' (BitVec.ofNat 64 a) 8 = BitVec.ofNat 64 bs.length ∧ ∀ i b, bs[i]? = some b → (m' (BitVec.ofNat 64 (a + 8 + i))).toNat = b.toNat := by
  subst hS
  intro a bs e
  obtain ⟨h1, h2⟩ := h a bs e
  obtain ⟨h3, h4⟩ := H a bs e
  have same : ∀ i, i < 8 + bs.length → m' (BitVec.ofNat 64 (a + i)) = m (BitVec.ofNat 64 (a + i)) := fun i hi => by
    refine o _ ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact (h4 i hi).1
  refine ⟨?_, fun i b hb => ?_⟩
  · rw [← h1]; exact Code.ld_congr fun i hi => by rw [ofNat_add]; exact same i (by omega)
  · have : i < bs.length := (List.getElem?_eq_some_iff.1 hb).1
    rw [Nat.add_assoc, same (8 + i) (by omega), ← Nat.add_assoc]; exact h2 i b hb

/-- A store of a number or a truth at a place: the cell has it there, and the bytes too. -/
theorem Rep.put {Λ : Lays} {L : Map} {Z : Site} {s : St} {m : Mem} (F : Fits Λ) (H : Z.Ok) {d : Nat} (R : Rep Λ Z L d s.mem m)
    {c : Nat} {l : Loc} {p : List Step} {t : Sh} {o : Nat} {u : IntTy} {x : V} {w : W} {v : V} (hl : L c = some l) (hro : l.ro = false) (hc0 : cont s.mem c = some v) (hp : l.leads Λ p t o) (hf : t.flat = true) (hu : t.ty = some u) (hx : Enc Λ L t x w) :
    ∃ s', s.put c p x = some s' ∧ Rep Λ Z L d s'.mem (st m (BitVec.ofNat 64 (l.base + o)) u.bytes w) ∧ Moves Λ Z L s.mem s'.mem m (st m (BitVec.ofNat 64 (l.base + o)) u.bytes w) := by
  obtain ⟨⟨_, h, ct⟩, hc, hc1⟩ := Option.bind_eq_some_iff.1 hc0
  simp only at hc1; subst hc1
  have hv := R.says c l v hl hc0
  obtain ⟨old, ho, _⟩ := hv p t o hp
  obtain ⟨v', hv'⟩ := Own.put_some x (by rw [ho]; rfl : (v.at p).isSome)
  have B := ty_bytes hu
  have sz := ty_size (Λ := Λ) hu
  have win := Loc.leads.within F hp
  have top := R.top c l hl
  have clen : c < s.mem.length := (List.getElem?_eq_some_iff.1 hc).1
  -- what lies apart is as it was
  have far : ∀ c' l' q t' o' n', L c' = some l' → l'.leads Λ q t' o' → 0 < n' → n' ≤ t'.size Λ → (cont s.mem c').isSome → (c' = c → ¬ p <+: q ∧ ¬ q <+: p) →
      ld (st m (BitVec.ofNat 64 (l.base + o)) u.bytes w) (BitVec.ofNat 64 (l'.base + o')) n' = ld m (BitVec.ofNat 64 (l'.base + o')) n' := by
    intro c' l' q t' o' n' hl' hq h0 hn lv hne
    have w' := Loc.leads.within F hq
    have top' := R.top c' l' hl'
    by_cases e : c' = c
    · subst e; rw [hl] at hl'; simp at hl'; subst hl'
      have := way_apart F hp.1 hq.1 (hne rfl).1 (hne rfl).2
      exact ld_apart (by omega) (by omega) (by omega)
    · have := R.apart c c' l l' hl hl' (Ne.symm e) (by rw [hc0]; rfl) lv hro (by omega) (by omega)
      exact ld_apart (by omega) (by omega) (by omega)
  have lv0 : (cont s.mem c).isSome := by rw [hc0]; rfl
  -- which cells are there does not change
  have cs : ∀ c', cont (s.mem.set c ⟨some v', h, ct⟩) c' = if c' = c then some v' else cont s.mem c' := by
    intro c'
    by_cases e : c' = c
    · subst e; simp [cont, clen]
    · rw [ite_eq_right e]; simp only [cont, List.getElem?_set_ne (Ne.symm e)]
  have lvs : ∀ c', (cont (s.mem.set c ⟨some v', h, ct⟩) c').isSome → (cont s.mem c').isSome := by
    intro c' h; rw [cs] at h; split at h
    · rename_i e; rw [e]; exact lv0
    · exact h
  have hA : ∀ i < u.bytes, Z.A (l.base + o + i) := fun i hi => by rw [Nat.add_assoc]; exact R.area c l hl hro (o + i) (by omega)
  have out : ∀ x : W, ¬ Z.A x.toNat → st m (BitVec.ofNat 64 (l.base + o)) u.bytes w x = m x := fun z hz => Code.st_out fun i hi e => hz (by
    rw [ofNat_add] at e; subst e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hA i hi)
  refine ⟨{ s with mem := s.mem.set c ⟨some v', h, ct⟩ }, ?_, ⟨?_, ?_, R.cnt, R.top, R.off, R.area, ?_, ?_, text_out H rfl out R.text⟩, ?_⟩
  · simp [St.put, hc, hv']
  · intro c' k0 e h0
    by_cases e1 : c' = c
    · subst e1; simp [clen] at e; subst e; exact R.homes c' ⟨some v, h, ct⟩ hc rfl
    · rw [List.getElem?_set_ne (Ne.symm e1)] at e; exact R.homes c' k0 e h0
  · intro c' l' h; simpa using R.here c' l' h
  · intro c1 c2 l1 l2 h1 h2 h3 h4 h5; exact R.apart c1 c2 l1 l2 h1 h2 h3 (lvs _ h4) (lvs _ h5)
  · intro c' l' y hl' hy
    rw [cs] at hy
    by_cases e : c' = c
    · subst e; rw [hl] at hl'; simp at hl'; subst hl'
      simp only [ite_true, Option.some.injEq] at hy; subst hy
      intro q t' o' hq
      by_cases h1 : p <+: q
      · obtain ⟨r, rfl⟩ := h1
        have hq1 := hq.1
        obtain ⟨u1, a, b, w1, w2, rfl⟩ := way_split hq1
        rw [hp.1] at w1; simp at w1; obtain ⟨rfl, rfl⟩ := w1
        cases r with
        | cons s r => exact (flat_end (ty_word hu) w2).elim
        | nil =>
          rw [way_nil] at w2; simp at w2; obtain ⟨rfl, rfl⟩ := w2
          refine ⟨x, by have := (Own.put_at hv').1 []; simpa [V.at] using this, fun u' hu' => ?_, fun ha => by cases t <;> simp [Sh.flat, Sh.isArr] at hf ha⟩
          rw [hu] at hu'; simp at hu'; subst hu'
          have cw := ty_canon hu hx
          refine ⟨by rw [Nat.add_zero, canon_ld_st B.2.1 B.2.2, cw]; exact hx, fun h0 => ?_⟩
          have : u = tru ∧ t = .bool := by
            cases t <;> simp [Sh.ty, Sh.flat] at hu hf
            · obtain ⟨hw, rfl⟩ := hu; rcases wide_cases hw with rfl | rfl | rfl | rfl <;> simp [ity] at h0
            · exact ⟨hu.symm, rfl⟩
          obtain ⟨rfl, rfl⟩ := this
          obtain ⟨b, rfl, rfl⟩ := hx
          have g : ld (st m (BitVec.ofNat 64 (l.base + o)) 1 (if b = true then 1 else 0)) (BitVec.ofNat 64 (l.base + o)) 1 = if b = true then 1 else 0 := by
            simp only [ld, st]; cases b <;> simp
          rw [Nat.add_zero, show tru.bytes = 1 from rfl, g]; cases b <;> decide
      · by_cases h2 : q <+: p
        · obtain ⟨r, rfl⟩ := h2
          obtain ⟨u1, a, b, w1, w2, rfl⟩ := way_split hp.1
          rw [hq.1] at w1; simp at w1; obtain ⟨rfl, rfl⟩ := w1
          obtain ⟨x1, hx1, y1⟩ := hv q t' o' hq
          have at' := Own.put_in hv'
          rw [hx1] at at'; simp only [Option.bind_some] at at'
          cases r with
          | nil => exact (h1 (by simp)).elim
          | cons s1 r =>
            have some' : (v'.at q).isSome := by
              have := (Own.put_at hv').1 []
              rw [List.append_assoc, Own.at_append] at this
              cases e : v'.at q with | none => simp [e, V.at] at this | some => rfl
            obtain ⟨x2, hx2⟩ := Option.isSome_iff_exists.1 some'
            refine ⟨x2, hx2, fun u' hu' => (flat_end (ty_word hu') w2).elim, fun ha => ?_⟩
            obtain ⟨vs, rfl, hn, hm⟩ := y1.2 ha
            rw [hx2] at at'
            cases s1 with
            | part _ _ => simp [V.put] at at'
            | elem i =>
              obtain ⟨t1, o1, rfl, ha1, w3, rfl⟩ := way_elem w2
              simp only [V.put] at at'
              have hq2 := Loc.leads.arr F hq
              obtain ⟨rfl, rfl, hsh⟩ := hq2
              split at at'
              · obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.1 at'.symm
                refine ⟨_, rfl, by simpa using hn, ?_⟩
                have : 8 ≤ l.size Λ := by unfold Loc.size; rw [hsh]; simp only []; omega
                rw [← hm]; exact ld_apart (by omega) (by omega) (by omega)
              · cases at'
        · obtain ⟨x1, hx1, y1⟩ := hv q t' o' hq
          refine ⟨x1, by rw [Own.put_apart hv' h1 h2]; exact hx1, fun u' hu' => ?_, fun ha => ?_⟩
          · have sz' := ty_size (Λ := Λ) hu'; have B' := ty_bytes hu'
            rw [far _ l q t' o' u'.bytes hl hq (by omega) (by omega) lv0 (fun _ => ⟨h1, h2⟩), far _ l q t' o' 1 hl hq (by omega) (by omega) lv0 (fun _ => ⟨h1, h2⟩)]
            exact y1.1 u' hu'
          · rw [far _ l q t' o' 8 hl hq (by omega) (by cases t' <;> simp [Sh.isArr] at ha; simp [Sh.size]) lv0 (fun _ => ⟨h1, h2⟩)]; exact y1.2 ha
    · simp only [e, ite_false] at hy
      have lv : (cont s.mem c').isSome := by rw [hy]; rfl
      intro q t' o' hq
      obtain ⟨x1, hx1, y1⟩ := R.says c' l' y hl' hy q t' o' hq
      refine ⟨x1, hx1, fun u' hu' => ?_, fun ha => ?_⟩
      · have sz' := ty_size (Λ := Λ) hu'; have B' := ty_bytes hu'
        rw [far c' l' q t' o' u'.bytes hl' hq (by omega) (by omega) lv (fun h => (e h).elim), far c' l' q t' o' 1 hl' hq (by omega) (by omega) lv (fun h => (e h).elim)]
        exact y1.1 u' hu'
      · rw [far c' l' q t' o' 8 hl' hq (by omega) (by cases t' <;> simp [Sh.isArr] at ha; simp [Sh.size]) lv (fun h => (e h).elim)]; exact y1.2 ha
  · refine ⟨rfl, fun c' k0 e h0 => ?_, fun e h => Own.Homes.put (s := s) (c := c) (p := p) (x := x) h (by simp [St.put, hc, hv']), out, fun c' l' q w0 t' o' hl' lv hq => ?_⟩
    · by_cases e1 : c' = c
      · subst e1; rw [hc] at e; cases e; exact ⟨⟨some v', h, ct⟩, by simp [clen], rfl, rfl⟩
      · exact ⟨k0, by simp only [List.getElem?_set_ne (Ne.symm e1)]; exact e, h0, rfl⟩
    · refine far c' l' q _ o' 8 hl' hq (by omega) (by simp [Sh.size]) lv (fun e => ?_)
      subst e; rw [hl] at hl'; simp at hl'; subst hl'
      constructor
      · rintro ⟨r, rfl⟩
        obtain ⟨u1, a, b, w1, w2, rfl⟩ := way_split hq.1
        rw [hp.1] at w1; simp at w1; obtain ⟨rfl, rfl⟩ := w1
        cases r with
        | nil => rw [way_nil] at w2; simp at w2; obtain ⟨rfl, _⟩ := w2; simp [Sh.flat] at hf
        | cons s r => exact flat_end (ty_word hu) w2
      · rintro ⟨r, rfl⟩
        obtain ⟨u1, a, b, w1, w2, rfl⟩ := way_split hp.1
        rw [hq.1] at w1; simp at w1; obtain ⟨rfl, rfl⟩ := w1
        cases r with
        | nil => rw [way_nil] at w2; simp at w2; obtain ⟨rfl, _⟩ := w2; simp [Sh.flat] at hf
        | cons s r => exact flat_end (t := .ptr w0 t') rfl w2

/-- A place that the machine may read: off its stack. -/
theorem Rep.free {Λ : Lays} {Z : Site} {L : Map} {d : Nat} {mem : List Cell} {m : Mem} (F : Fits Λ) (R : Rep Λ Z L d mem m) {c : Nat} {l : Loc} {p : List Step} {t : Sh} {o n : Nat} (hl : L c = some l) (hp : l.leads Λ p t o)
    (hn : n ≤ t.size Λ) : ¬ Z.k.owns (BitVec.ofNat 64 (l.base + o)) n := by
  rintro ⟨i, hi, h1, h2⟩
  have w := Loc.leads.within F hp; have top := R.top c l hl
  rw [ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1 h2
  exact R.off c l hl (o + i) (by omega) ⟨by omega, by omega⟩

theorem byte_word {m : Mem} {x : W} {b : UInt8} (h : (m x).toNat = b.toNat) : (ity 8 false).canon (ld m x 1) = BitVec.ofInt 64 b.toNat := by
  have h8 := b.toNat_lt
  have e : ld m x 1 = BitVec.ofInt 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [ld, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofInt, h]
    simp; omega
  rw [e]
  show BitVec.ofInt 64 ((ity 8 false).val _) = _
  rw [val_in rfl (by simp [Own.inRange]; omega)]

/-- The text of a string is a new cell, there for good, and nothing is written into it. -/
theorem Rep.str {Λ : Lays} {Z : Site} {L : Map} {d : Nat} {s : St} {m : Mem} {t : T} (H : Z.Ok) (R : Rep Λ Z L d s.mem m) {bs : List UInt8} {a : Nat} (h : Z.S a bs = true) :
    ∃ L', Grow L L' ∧ L' s.mem.length = some ⟨a, .arr (.num 8 false), bs.length, true⟩ ∧ Rep Λ Z L' d (s.new 0 t (.arr (bs.map fun b => .int b.toNat))).2.mem m ∧
      Moves Λ Z L s.mem (s.new 0 t (.arr (bs.map fun b => .int b.toNat))).2.mem m m := by
  obtain ⟨h1, h2⟩ := H a bs h
  obtain ⟨h3, h4⟩ := R.text a bs h
  have new : ∀ c l, L c = some l → c ≠ s.mem.length := fun c l e => Nat.ne_of_lt (R.here c l e)
  have sz : (⟨a, .arr (.num 8 false), bs.length, true⟩ : Loc).size Λ = 8 + bs.length := by simp [Loc.size, Sh.size]
  have ct : ∀ c, cont (s.mem ++ [⟨some (.arr (bs.map fun b => .int b.toNat)), 0, t⟩]) c = if c = s.mem.length then some (.arr (bs.map fun b => .int b.toNat)) else cont s.mem c := by
    intro c
    rcases Nat.lt_trichotomy c s.mem.length with e | e | e
    · rw [ite_eq_right (by omega)]; simp only [cont, List.getElem?_append_left e]
    · subst e; simp [cont]
    · rw [ite_eq_right (by omega)]; simp only [cont]; rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  refine ⟨fun c => if c = s.mem.length then some ⟨a, .arr (.num 8 false), bs.length, true⟩ else L c, fun c l e => ?_, by simp, ?_, ?_⟩
  · simp only [new c l e, ite_false]; exact e
  · -- what is asked of a cell: it is an old one, or this
    have two : ∀ {c l}, (if c = s.mem.length then some ⟨a, .arr (.num 8 false), bs.length, true⟩ else L c) = some l → (c = s.mem.length ∧ l = ⟨a, .arr (.num 8 false), bs.length, true⟩) ∨ (c ≠ s.mem.length ∧ L c = some l) := by
      intro c l e; split at e
      · simp at e; exact .inl ⟨by assumption, e.symm⟩
      · exact .inr ⟨by assumption, e⟩
    -- where something may be written the text does not lie
    have far : ∀ c l, L c = some l → l.ro = false → 0 < l.size Λ → l.base + l.size Λ ≤ a ∨ a + (8 + bs.length) ≤ l.base := by
      intro c l e ro pos
      have ar := R.area c l e ro
      by_cases g : l.base + l.size Λ ≤ a
      · exact .inl g
      · by_cases g' : a + (8 + bs.length) ≤ l.base
        · exact .inr g'
        · exfalso
          by_cases q : a ≤ l.base
          · have := (h2 (l.base - a) (by omega)).1
            rw [show a + (l.base - a) = l.base + 0 by omega] at this; exact this (ar 0 pos)
          · have := (h2 0 (by omega)).1
            rw [show a + 0 = l.base + (a - l.base) by omega] at this; exact this (ar _ (by omega))
    refine ⟨fun c k e hk => ?_, fun c l e => ?_, fun c l e => ?_, fun c l e => ?_, fun c l e i hi => ?_, fun c l e ro i hi => ?_, fun c c' l l' e e' ne v v' ro p p' => ?_, fun c l v e hv p u o hp => ?_, R.text⟩
    · simp only [St.new] at e
      by_cases g : c < s.mem.length
      · rw [List.getElem?_append_left g] at e; exact R.homes c k e hk
      · rw [List.getElem?_append_right (by omega)] at e
        cases q : c - s.mem.length with
        | zero => simp [q] at e; subst e; exact Nat.zero_le _
        | succ n => simp [q] at e
    · simp only [St.new, List.length_append, List.length_singleton]
      rcases two e with ⟨rfl, _⟩ | ⟨_, e⟩
      · omega
      · have := R.here c l e; omega
    · rcases two e with ⟨_, rfl⟩ | ⟨_, e⟩
      · show bs.length < _; omega
      · exact R.cnt c l e
    · rcases two e with ⟨_, rfl⟩ | ⟨_, e⟩
      · rw [sz]; exact h1
      · exact R.top c l e
    · rcases two e with ⟨_, rfl⟩ | ⟨_, e⟩
      · exact (h2 i (by rw [sz] at hi; exact hi)).2
      · exact R.off c l e i hi
    · rcases two e with ⟨_, rfl⟩ | ⟨_, e⟩
      · simp at ro
      · exact R.area c l e ro i hi
    · simp only [St.new, ct] at v v'
      rcases two e with ⟨_, rfl⟩ | ⟨n, e⟩
      · simp at ro
      · rcases two e' with ⟨_, rfl⟩ | ⟨n', e'⟩
        · rw [sz]; exact far c l e ro p
        · rw [ite_eq_right n] at v; rw [ite_eq_right n'] at v'; exact R.apart c c' l l' e e' ne v v' ro p p'
    · simp only [St.new, ct] at hv
      rcases two e with ⟨g, rfl⟩ | ⟨n, e⟩
      · rw [ite_eq_left g] at hv; cases hv
        obtain ⟨w, inn⟩ := hp
        cases p with
        | nil =>
          simp only [way, Option.some.injEq, Prod.mk.injEq] at w; obtain ⟨rfl, rfl⟩ := w
          exact ⟨_, rfl, fun u hu => by simp [Sh.ty] at hu, fun _ => ⟨_, rfl, by simp, h3⟩⟩
        | cons q p =>
          cases q with
          | part _ _ => simp [way] at w
          | elem i =>
            cases p with
            | cons q p => cases q <;> simp [way, Sh.isArr] at w
            | nil =>
              simp only [way, Sh.isArr, Bool.false_eq_true, ite_false, Option.map_some, Option.some.injEq, Prod.mk.injEq, Sh.size] at w
              obtain ⟨rfl, rfl⟩ := w
              have hi : i < bs.length := inn
              have rd := h4 i bs[i] (List.getElem?_eq_getElem hi)
              refine ⟨.int bs[i].toNat, by simp [V.at, Own.nth_eq, hi], fun u hu => ?_, fun g => by simp [Sh.isArr] at g⟩
              simp only [Sh.ty, wide, Nat.reduceEqDiff, decide_true, decide_false, Bool.or_false, ite_true, Option.some.injEq] at hu; subst hu
              have b8 : bs[i].toNat < 256 := bs[i].toNat_lt
              refine ⟨⟨_, rfl, ?_, ?_⟩, fun g => by simp [ity] at g⟩
              · simp [Own.inRange]; omega
              · exact byte_word (by rw [show a + (8 + i * (8 / 8) + 0) = a + 8 + i by omega]; exact rd)
      · rw [ite_eq_right n] at hv; obtain ⟨x, x1, x2⟩ := R.says c l v e hv p u o hp
        exact ⟨x, x1, x2.grow fun c l e => by simp only [new c l e, ite_false]; exact e⟩
  · refine ⟨rfl, fun c k e hk => ⟨k, ?_, hk, rfl⟩, fun e h => Own.Homes.new (s := s) h (Nat.zero_le _), fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
    simp only [St.new]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e

end Ki.Join
