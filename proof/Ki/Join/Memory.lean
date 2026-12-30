import Ki.Join.Words
import Ki.Code.Threads
import Ki.Own.Ops
import Ki.Own.Local
/-!
# Cells and bytes

Where a cell of the one reading lies among the bytes of the other (`Map`), which word stands for which value (`Enc`), and what it is that memory says the
same in both (`Rep`). Then: a store of a number at a place changes in the bytes what it changes in the cells (`Rep.put`).
-/
namespace Ki.Join
open Ki.Own (T V Step E St Cell)
open Ki.Code (W Mem Stack ld st)

/-- Where a cell lies: its first byte, what it holds, and, of an array, how many elements. -/
structure Loc where
  base : Nat
  sh : Sh
  cnt : Nat

def Loc.size (Λ : Lays) (l : Loc) : Nat := match l.sh with | .arr t => 8 + l.cnt * t.size Λ | t => t.size Λ
abbrev Map := Nat → Option Loc

/-- An array has elements as far as its length. -/
def Loc.has (l : Loc) : List Step → Prop | .elem i :: _ => i < l.cnt | _ => True
/-- The way p leads from the start of the cell to a t, o bytes on. -/
def Loc.leads (Λ : Lays) (l : Loc) (p : List Step) (t : Sh) (o : Nat) : Prop := way Λ l.sh p = some (t, o) ∧ l.has p

/-- The word x stands for the value v, one of shape t. -/
def Enc (Λ : Lays) (L : Map) (t : Sh) (v : V) (x : W) : Prop := match t with
  | .num w s => ∃ n, v = .int n ∧ Own.inRange w s n = true ∧ x = BitVec.ofInt 64 n
  | .bool => ∃ b, v = .bit b ∧ x = if b then 1 else 0
  | .ptr t => ∃ c p l o, v = .ptr c p ∧ L c = some l ∧ l.leads Λ p t o ∧ x = BitVec.ofNat 64 (l.base + o)
  | .unit => v = .unit
  | _ => True

/-- The bytes from a on say the value v, one of shape t: a number, a truth, a pointer; of an array this is its length. -/
def Lies (Λ : Lays) (L : Map) (m : Mem) (a : Nat) (cnt : Nat) (t : Sh) (v : V) : Prop :=
  (∀ u, t.ty = some u → Enc Λ L t v (u.canon (ld m (BitVec.ofNat 64 a) u.bytes)) ∧ (u.top = 0 → (ld m (BitVec.ofNat 64 a) 1).toNat < 2)) ∧
  (t.isArr = true → ∃ vs, v = .arr vs ∧ vs.length = cnt ∧ ld m (BitVec.ofNat 64 a) 8 = BitVec.ofNat 64 cnt)

/-- The cells of the map are apart, off the stack of the machine, and within the addresses there are. -/
structure Laid (Λ : Lays) (L : Map) (k : Stack) : Prop where
  cnt : ∀ c l, L c = some l → l.cnt < 2 ^ 64
  top : ∀ c l, L c = some l → l.base + l.size Λ ≤ 2 ^ 64
  off : ∀ c l, L c = some l → ∀ i < l.size Λ, ¬ (k.lim ≤ l.base + i + Code.guard ∧ l.base + i < k.top)
  apart : ∀ c c' l l', L c = some l → L c' = some l' → c ≠ c' → l.base + l.size Λ ≤ l'.base ∨ l'.base + l'.size Λ ≤ l.base

/-- Every cell of the map is there, stays till a region up to D ends, and its bytes say what it holds. -/
def Rep (Λ : Lays) (L : Map) (D : Nat) (mem : List Cell) (m : Mem) : Prop :=
  ∀ c l, L c = some l → ∃ v h t, mem[c]? = some ⟨some v, h, t⟩ ∧ h ≤ D ∧ ∀ p u o, l.leads Λ p u o → ∃ x, v.at p = some x ∧ Lies Λ L m (l.base + o) l.cnt u x

/-- What a run may do to the bytes: none changes outside the cells of the map, and no pointer in these. -/
structure Moves (Λ : Lays) (L : Map) (m m' : Mem) : Prop where
  io : m'.io = m.io
  out : ∀ x : W, (∀ c l, L c = some l → ¬ (l.base ≤ x.toNat ∧ x.toNat < l.base + l.size Λ)) → m' x = m x
  ptr : ∀ c l p u o, L c = some l → l.leads Λ p (.ptr u) o → ld m' (BitVec.ofNat 64 (l.base + o)) 8 = ld m (BitVec.ofNat 64 (l.base + o)) 8

theorem Moves.refl {m : Mem} : Moves Λ L m m := ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
theorem Moves.trans {m1 m2 m3 : Mem} (a : Moves Λ L m1 m2) (b : Moves Λ L m2 m3) : Moves Λ L m1 m3 :=
  ⟨b.io.trans a.io, fun x h => (b.out x h).trans (a.out x h), fun c l p u o h g => (b.ptr c l p u o h g).trans (a.ptr c l p u o h g)⟩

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

/-- A store of a number or a truth at a place: the cell has it there, and the bytes too. -/
theorem Rep.put {Λ : Lays} {L : Map} {k : Stack} {D : Nat} {s : St} {m : Mem} (F : Fits Λ) (G : Laid Λ L k) (R : Rep Λ L D s.mem m)
    {c : Nat} {l : Loc} {p : List Step} {t : Sh} {o : Nat} {u : IntTy} {x : V} {w : W} (hl : L c = some l) (hp : l.leads Λ p t o) (hf : t.flat = true) (hu : t.ty = some u) (hx : Enc Λ L t x w) :
    ∃ s', s.put c p x = some s' ∧ Rep Λ L D s'.mem (st m (BitVec.ofNat 64 (l.base + o)) u.bytes w) ∧ Moves Λ L m (st m (BitVec.ofNat 64 (l.base + o)) u.bytes w) := by
  obtain ⟨v, h, ct, hc, hD, hv⟩ := R c l hl
  obtain ⟨old, ho, _⟩ := hv p t o hp
  obtain ⟨v', hv'⟩ := Own.put_some x (by rw [ho]; rfl : (v.at p).isSome)
  have B := ty_bytes hu
  have sz := ty_size (Λ := Λ) hu
  have win := Loc.leads.within F hp
  have top := G.top c l hl
  have clen : c < s.mem.length := (List.getElem?_eq_some_iff.1 hc).1
  -- what lies apart is as it was
  have far : ∀ c' l' q t' o' n', L c' = some l' → l'.leads Λ q t' o' → n' ≤ t'.size Λ → (c' = c → ¬ p <+: q ∧ ¬ q <+: p) →
      ld (st m (BitVec.ofNat 64 (l.base + o)) u.bytes w) (BitVec.ofNat 64 (l'.base + o')) n' = ld m (BitVec.ofNat 64 (l'.base + o')) n' := by
    intro c' l' q t' o' n' hl' hq hn hne
    have w' := Loc.leads.within F hq
    have top' := G.top c' l' hl'
    by_cases e : c' = c
    · subst e; rw [hl] at hl'; simp at hl'; subst hl'
      have := way_apart F hp.1 hq.1 (hne rfl).1 (hne rfl).2
      exact ld_apart (by omega) (by omega) (by omega)
    · have := G.apart c' c l' l hl' hl e
      exact ld_apart (by omega) (by omega) (by omega)
  refine ⟨{ s with mem := s.mem.set c ⟨some v', h, ct⟩ }, ?_, ?_, ?_⟩
  · simp [St.put, hc, hv']
  · intro c' l' hl'
    by_cases e : c' = c
    · subst e; rw [hl] at hl'; simp at hl'; subst hl'
      refine ⟨v', h, ct, by simp [clen], hD, fun q t' o' hq => ?_⟩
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
            rw [far _ l q t' o' u'.bytes hl hq (by omega) (fun _ => ⟨h1, h2⟩), far _ l q t' o' 1 hl hq (by omega) (fun _ => ⟨h1, h2⟩)]
            exact y1.1 u' hu'
          · rw [far _ l q t' o' 8 hl hq (by cases t' <;> simp [Sh.isArr] at ha; simp [Sh.size]) (fun _ => ⟨h1, h2⟩)]; exact y1.2 ha
    · obtain ⟨v1, h1, t1, hc1, hD1, hv1⟩ := R c' l' hl'
      refine ⟨v1, h1, t1, by simp only [List.getElem?_set_ne (Ne.symm e)]; exact hc1, hD1, fun q t' o' hq => ?_⟩
      obtain ⟨x1, hx1, y1⟩ := hv1 q t' o' hq
      refine ⟨x1, hx1, fun u' hu' => ?_, fun ha => ?_⟩
      · have sz' := ty_size (Λ := Λ) hu'; have B' := ty_bytes hu'
        rw [far c' l' q t' o' u'.bytes hl' hq (by omega) (fun h => (e h).elim), far c' l' q t' o' 1 hl' hq (by omega) (fun h => (e h).elim)]
        exact y1.1 u' hu'
      · rw [far c' l' q t' o' 8 hl' hq (by cases t' <;> simp [Sh.isArr] at ha; simp [Sh.size]) (fun h => (e h).elim)]; exact y1.2 ha
  · refine ⟨rfl, fun z hz => ?_, fun c' l' q t' o' hl' hq => ?_⟩
    · refine Code.st_out fun i hi e => hz c l hl ?_
      rw [ofNat_add] at e; subst e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · refine far c' l' q _ o' 8 hl' hq (by simp [Sh.size]) (fun e => ?_)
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
        | cons s r => exact flat_end (t := .ptr t') rfl w2

/-- A place that the machine may read: off its stack. -/
theorem Laid.free {Λ : Lays} {L : Map} {k : Stack} (F : Fits Λ) (G : Laid Λ L k) {c : Nat} {l : Loc} {p : List Step} {t : Sh} {o n : Nat} (hl : L c = some l) (hp : l.leads Λ p t o) (hn : n ≤ t.size Λ) :
    ¬ k.owns (BitVec.ofNat 64 (l.base + o)) n := by
  rintro ⟨i, hi, h1, h2⟩
  have w := Loc.leads.within F hp; have top := G.top c l hl
  rw [ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1 h2
  exact G.off c l hl (o + i) (by omega) ⟨by omega, by omega⟩

end Ki.Join
