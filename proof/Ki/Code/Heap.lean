import Ki.Code.Lanes
/-!
The memory of `box` and of the arrays of the heap: what the pieces that take a cell and give it back do to the memory (`take`, `give`; that they do is shown in
`HeapX86.lean`, `HeapArm.lean`, `HeapRv.lean`), and what comes of it: a cell that is taken is apart from every cell in use, and no cell in use is changed
(`take_new`, `give_back`, `Heap.write`).

The record of a thread (examples/box.s) begins at the word 8 bytes after its register: 128 the free address, downwards, 0 as long as nothing was taken; 136 the lowest one;
144 not 0 when the lists are in use; 144 + 8 k the first free cell of the size k, 0 for none; a free cell begins with the address of the next.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec
abbrev Bytes := W → BitVec 8

/-- The word of 8 bytes at a. -/
def wd (m : Bytes) (a : W) : W := ld m a 8
/-- n bytes from a on become 0. -/
def zeros (m : Bytes) (a : W) (n : Nat) : Bytes := fun q => if (q - a).toNat < n then 0 else m q

/-- The memory of the main thread, if its record is R: above 4 GiB, or not. -/
def lowest (R : W) : W := if R >>> 32 = 0 then 0x30000000 else 0x3000000000
def highest (R : W) : W := if R >>> 32 = 0 then 0x40000000 else 0x3c00000000

/-- A cell of c bytes, of the list l bytes after the record; t is the register of the thread. The cell and the memory after, or none: there is no more, and the program stops. -/
def take (t : W) (m : Bytes) (c l : W) : Option (W × Bytes) :=
  let R := wd m (t + 8)
  if wd m (R + 144) ≠ 0 ∧ wd m (R + l) ≠ 0 then some (wd m (R + l), st8 m (R + l) (wd m (wd m (R + l))))
  else
    let p := wd m (R + 128)
    let m1 := if p = 0 then st8 m (R + 136) (lowest R) else m
    let q := if p = 0 then highest R else p
    if (q - wd m1 (R + 136)).ult c then none else some (q - c, st8 m1 (R + 128) (q - c))

/-- The cell a goes to the list l bytes after the record. -/
def give (t : W) (m : Bytes) (a l : W) : Bytes :=
  let R := wd m (t + 8)
  let m1 := if wd m (R + 144) = 0 then st8 (zeros m (R + 152) 712) (R + 144) 1 else m
  st8 (st8 m1 a (wd m1 (R + l))) (R + l) a

/-- The lists of the record R made ready: they are empty, if they were not in use. -/
def ready (R : W) (m : Bytes) : Bytes := if wd m (R + 144) = 0 then st8 (zeros m (R + 152) 712) (R + 144) 1 else m
theorem give_eq (t : W) (m : Bytes) (a l : W) :
    give t m a l = st8 (st8 (ready (wd m (t + 8)) m) a (wd (ready (wd m (t + 8)) m) (wd m (t + 8) + l))) (wd m (t + 8) + l) a := rfl

/-- The cell for an array of n elements of s bytes: its bytes, and where the head of its list lies in the record. None: it is too long. -/
def fit (n s : W) : Option (W × W) :=
  let n1 := if n = 0 then 1 else n
  if n1 >>> 36 = 0 then
    let b := n1 * s + 8
    if (1024 : W).ult b then
      let e := Nat.log2 (b - 1).toNat + 1
      if 35 < e then none else some ((1 : W) <<< e, BitVec.ofNat 64 (8 * e + 576))
    else some ((b + 15) &&& 0xfffffffffffffff0, ((b + 15) &&& 0xfffffffffffffff0) >>> 1 + 144)
  else none

/-- A cell for an array of n elements of s bytes; and the array a back to its list. -/
def newArr (t : W) (m : Bytes) (n s : W) : Option (W × Bytes) := (fit n s).bind fun x => take t m x.1 x.2
def freeArr (t : W) (m : Bytes) (a s : W) : Option Bytes := (fit (wd m a) s).map fun x => give t m a x.2

/-- How many bytes a cell of the size k has. -/
def size (k : Nat) : Nat := if k ≤ 64 then 16 * k else 2 ^ (k - 54)

/-! Words. -/
theorem wd_congr {m m' : Bytes} {a : W} (h : ∀ x : W, (x - a).toNat < 8 → m' x = m x) : wd m' a = wd m a :=
  ld_congr (n := 8) fun i hi => h _ (by rw [at_off a (by omega)]; exact hi)
theorem wd_same (m : Bytes) (a x : W) : wd (st8 m a x) a = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  show (ld (st8 m a x) a 8).getLsbD j = _
  rw [ld_bit _ _ 8 j (by omega)]
  simp only [st8, at_off a (show j / 8 < 2 ^ 64 by omega), show j / 8 < 8 by omega, ite_true]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, show j % 8 < 8 by omega, decide_true, Bool.true_and]
  congr 1; omega
theorem st8_out {m : Bytes} {a x q : W} (h : 8 ≤ (q - a).toNat) : st8 m a x q = m q := by
  simp only [st8, show ¬ (q - a).toNat < 8 by omega, ite_false]
theorem wd_other (m : Bytes) (a b x : W) (h1 : 8 ≤ (b - a).toNat) (h2 : (b - a).toNat ≤ 2 ^ 64 - 8) : wd (st8 m a x) b = wd m b :=
  wd_congr fun q hq => st8_out (by bv_omega)
theorem wd_zeros (m : Bytes) (a b : W) (n : Nat) (hn : n < 2 ^ 63) (h : (b - a).toNat + 8 ≤ n) : wd (zeros m a n) b = 0 := by
  have e : ∀ i < 8, zeros m a n (b + BitVec.ofNat 64 i) = (fun _ => 0) (b + BitVec.ofNat 64 i) := fun i hi => by
    have : (b + BitVec.ofNat 64 i - a).toNat < n := by bv_omega
    simp only [zeros, this, ite_true]
  show ld _ b 8 = _
  rw [ld_congr (m := fun _ => 0) e]
  simp [ld]

theorem size_ge {k : Nat} (h : 1 ≤ k) : 16 ≤ size k := by
  unfold size; split
  · omega
  · calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ (k - 54) := Nat.pow_le_pow_right (by decide) (by omega)
theorem size_lt {k : Nat} (h : k ≤ 89) : size k ≤ 2 ^ 35 := by
  unfold size; split
  · omega
  · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fits_first {n s : W} (hs : s.toNat < 2 ^ 26) (h : (if n = 0 then 1 else n) >>> 36 = 0) :
    ((if n = 0 then 1 else n) * s + 8).toNat = max n.toNat 1 * s.toNat + 8 ∧ max n.toNat 1 * s.toNat + 8 < 2 ^ 62 + 8 := by
  have e : (if n = 0 then (1 : W) else n).toNat = max n.toNat 1 := by
    split
    · rename_i h; subst h; rfl
    · rename_i h; have : n.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h'); omega
  generalize (if n = 0 then (1 : W) else n) = q at h e
  have q1 : q.toNat < 2 ^ 36 := by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    exact Nat.lt_of_div_eq_zero (by decide) this
  have p : max n.toNat 1 * s.toNat < 2 ^ 62 := by
    rw [← e]
    calc q.toNat * s.toNat ≤ q.toNat * 2 ^ 26 := Nat.mul_le_mul_left _ (Nat.le_of_lt hs)
      _ < 2 ^ 36 * 2 ^ 26 := Nat.mul_lt_mul_of_pos_right q1 (by decide)
      _ = 2 ^ 62 := by decide
  refine ⟨?_, by omega⟩
  rw [BitVec.toNat_add, BitVec.toNat_mul, e, Nat.mod_eq_of_lt (a := max n.toNat 1 * s.toNat) (by omega)]
  exact Nat.mod_eq_of_lt (by show _ + 8 < _; omega)

/-- What `fit` gives is a size of the lists, and the array has room in it: 8 bytes for its length, then n elements, or one if n is 0. -/
theorem fit_size {n s c l : W} (hs : s.toNat < 2 ^ 26) (h : fit n s = some (c, l)) :
    ∃ k, 1 ≤ k ∧ k ≤ 89 ∧ c = BitVec.ofNat 64 (size k) ∧ l = BitVec.ofNat 64 (144 + 8 * k) ∧ max n.toNat 1 * s.toNat + 8 ≤ size k := by
  unfold fit at h
  simp only at h
  by_cases h1 : (if n = 0 then (1 : W) else n) >>> 36 = 0
  · rw [ite_eq_left h1] at h
    obtain ⟨b1, b2⟩ := fits_first hs h1
    generalize (if n = 0 then (1 : W) else n) * s + 8 = b at h b1
    split at h
    · rename_i h2
      replace h2 : 1024 < b.toNat := by simpa [BitVec.ult] using h2
      split at h
      · cases h
      · rename_i h3
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h4, h5⟩ := h
        have c1 : (b - 1).toNat = b.toNat - 1 := by bv_omega
        rw [c1] at h3 h4 h5
        have l1 : b.toNat - 1 < 2 ^ (Nat.log2 (b.toNat - 1) + 1) := Nat.lt_log2_self
        generalize Nat.log2 (b.toNat - 1) + 1 = e at *
        have e1 : 10 < e := Nat.lt_of_not_le fun he => by
          have : 2 ^ e ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) he
          omega
        have sz : size (e + 54) = 2 ^ e := by unfold size; rw [ite_eq_right (by omega), Nat.add_sub_cancel]
        refine ⟨e + 54, by omega, by omega, ?_, ?_, by rw [sz]; omega⟩
        · rw [sz, ← h4]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; rw [show (1 : W).toNat = 1 from rfl, Nat.one_mul]
        · rw [← h5, show 144 + 8 * (e + 54) = 8 * e + 576 by omega]
    · rename_i h2
      replace h2 : b.toNat ≤ 1024 := by simpa [BitVec.ult] using h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h4, h5⟩ := h
      rw [mask _ _ 4 (by decide), show (b + 15).toNat = b.toNat + 15 by bv_omega] at h4 h5
      have sz : size ((b.toNat + 15) / 16) = 16 * ((b.toNat + 15) / 16) := by unfold size; rw [ite_eq_left (by omega)]
      refine ⟨(b.toNat + 15) / 16, by omega, by omega, ?_, ?_, by rw [sz]; omega⟩
      · rw [sz, ← h4]; congr 1; omega
      · rw [← h5]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; show (_ + 144) % _ = _; omega
  · rw [ite_eq_right h1] at h; cases h

/-- An array that has a cell is not so long that its bytes could not be counted. -/
theorem fit_count {o s : W} {x : W × W} (hs : s.toNat < 2 ^ 26) (h : fit o s = some x) : (o * s + 8).toNat = o.toNat * s.toNat + 8 ∧ o.toNat * s.toNat + 8 < 2 ^ 62 + 8 := by
  by_cases h0 : o = 0
  · subst h0; simp
  · unfold fit at h
    simp only at h
    by_cases h1 : (if o = 0 then (1 : W) else o) >>> 36 = 0
    · have := fits_first hs h1
      rw [ite_eq_right h0] at this
      have o1 : o.toNat ≠ 0 := fun h' => h0 (BitVec.eq_of_toNat_eq h')
      rwa [show max o.toNat 1 = o.toNat by omega] at this
    · rw [ite_eq_right h1] at h; cases h

theorem zeros_none (m : Bytes) (a : W) : zeros m a 0 = m := by funext q; simp [zeros]
/-- One word more at the end, or before the beginning. -/
theorem zeros_end (m : Bytes) (a b : W) (j : Nat) (hj : j < 1000) (hb : b = a + BitVec.ofNat 64 (8 * j)) : zeros (st8 m b 0) a (8 * j) = zeros m a (8 * (j + 1)) := by
  subst hb; funext q
  simp only [zeros, st8, BitVec.ofNat_eq_ofNat, BitVec.zero_ushiftRight, BitVec.setWidth_zero]
  by_cases h1 : (q - a).toNat < 8 * j
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : (q - a).toNat < 8 * (j + 1)
    · rw [ite_eq_left h2, ite_eq_left (by bv_omega)]
    · rw [ite_eq_right h2, ite_eq_right (by bv_omega)]
theorem zeros_begin (m : Bytes) (a b : W) (j : Nat) (hj : j < 1000) (hb : b = a + 8) : zeros (st8 m a 0) b (8 * j) = zeros m a (8 * (j + 1)) := by
  subst hb; funext q
  simp only [zeros, st8, BitVec.ofNat_eq_ofNat, BitVec.zero_ushiftRight, BitVec.setWidth_zero]
  by_cases h1 : (q - (a + 8#64)).toNat < 8 * j
  · rw [ite_eq_left h1, ite_eq_left (by bv_omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : (q - a).toNat < 8 * (j + 1)
    · rw [ite_eq_left h2, ite_eq_left (by bv_omega)]
    · rw [ite_eq_right h2, ite_eq_right (by bv_omega)]

/-! ### What holds of the record and the cells -/

/-- A cell: where it begins, and its size. -/
abbrev Cell := W × Nat
def Cell.has (c : Cell) (x : W) : Prop := c.1.toNat ≤ x.toNat ∧ x.toNat < c.1.toNat + size c.2
/-- No byte is in both. -/
def Apart (c d : Cell) : Prop := c.1.toNat + size c.2 ≤ d.1.toNat ∨ d.1.toNat + size d.2 ≤ c.1.toNat
theorem Apart.symm {c d : Cell} (h : Apart c d) : Apart d c := h.elim .inr .inl

/-- The free cells of the size k. -/
def ofSize (k : Nat) (l : List Cell) : List W := (l.filter (·.2 == k)).map (·.1)
/-- From h on, the first word of each leads to the next. -/
def Chain (m : Bytes) : W → List W → Prop
  | h, [] => h = 0
  | h, a :: l => h = a ∧ a ≠ 0 ∧ Chain m (wd m a) l

/-- The record R of the thread t is in order: `used` are the cells in use, `free` those that were given back, all between lo and hi. -/
structure Heap (t R : W) (m : Bytes) (lo hi : Nat) (free used : List Cell) : Prop where
  found : wd m (t + 8) = R
  bounds : 0 < lo ∧ lo ≤ hi ∧ hi < 2 ^ 64
  room : R.toNat + 864 < 2 ^ 64 ∧ t.toNat + 16 < 2 ^ 64
  record : R.toNat + 864 ≤ lo ∨ hi ≤ R.toNat + 128
  thread : t.toNat + 16 ≤ lo ∨ hi ≤ t.toNat + 8
  other : t.toNat + 16 ≤ R.toNat + 128 ∨ R.toNat + 864 ≤ t.toNat + 8
  first : wd m (R + 128) = 0 → used = [] ∧ free = [] ∧ lo = (lowest R).toNat ∧ hi = (highest R).toNat
  next : wd m (R + 128) ≠ 0 → (wd m (R + 136)).toNat = lo ∧ lo ≤ (wd m (R + 128)).toNat ∧ (wd m (R + 128)).toNat ≤ hi
  cell : ∀ c ∈ used ++ free, 1 ≤ c.2 ∧ c.2 ≤ 89 ∧ (wd m (R + 128)).toNat ≤ c.1.toNat ∧ c.1.toNat + size c.2 ≤ hi
  pair : (used ++ free).Pairwise Apart
  off : wd m (R + 144) = 0 → free = []
  chain : wd m (R + 144) ≠ 0 → ∀ k, 1 ≤ k → k ≤ 89 → Chain m (wd m (R + BitVec.ofNat 64 (144 + 8 * k))) (ofSize k free)

/-- Before the first cell: the record is all 0, and the memory of the main thread lies apart from it. -/
theorem Heap.start {t R : W} {m : Bytes} (found : wd m (t + 8) = R) (h0 : wd m (R + 128) = 0) (h1 : wd m (R + 144) = 0)
    (room : R.toNat + 864 < 2 ^ 64 ∧ t.toNat + 16 < 2 ^ 64)
    (record : R.toNat + 864 ≤ (lowest R).toNat ∨ (highest R).toNat ≤ R.toNat + 128)
    (thread : t.toNat + 16 ≤ (lowest R).toNat ∨ (highest R).toNat ≤ t.toNat + 8)
    (other : t.toNat + 16 ≤ R.toNat + 128 ∨ R.toNat + 864 ≤ t.toNat + 8) :
    Heap t R m (lowest R).toNat (highest R).toNat [] [] where
  found := found
  bounds := by unfold lowest highest; split <;> decide
  room := room
  record := record
  thread := thread
  other := other
  first := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  next := fun h => absurd h0 h
  cell := fun c hc => by simp at hc
  pair := .nil
  off := fun _ => rfl
  chain := fun h => absurd h1 h

theorem Chain.congr {m m' : Bytes} : ∀ {l : List W} {h : W}, (∀ a ∈ l, wd m' a = wd m a) → Chain m h l → Chain m' h l
  | [], _, _, c => c
  | a :: l, h, e, ⟨h1, h2, h3⟩ => ⟨h1, h2, by rw [e a (.head _)]; exact Chain.congr (fun b hb => e b (.tail _ hb)) h3⟩

theorem ofSize_mem {k : Nat} {l : List Cell} {a : W} : a ∈ ofSize k l ↔ (a, k) ∈ l := by
  simp only [ofSize, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨b, j⟩, ⟨h1, h2⟩, h3⟩; simp only at h2 h3; subst h2; subst h3; exact h1
  · intro h; exact ⟨(a, k), ⟨h, rfl⟩, rfl⟩

/-- The first of the size k, taken out. -/
theorem ofSize_cons {k : Nat} {a : W} {L : List W} : ∀ {l : List Cell}, ofSize k l = a :: L →
    ∃ l1 l2, l = l1 ++ (a, k) :: l2 ∧ ofSize k (l1 ++ l2) = L ∧ ∀ j, j ≠ k → ofSize j (l1 ++ l2) = ofSize j l
  | [], h => by simp [ofSize] at h
  | (b, j) :: l, h => by
    by_cases e : j = k
    · subst e
      simp only [ofSize, List.filter_cons, beq_self_eq_true, ite_true, List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h; subst h1
      refine ⟨[], l, rfl, h2, fun i hi => ?_⟩
      simp [ofSize, List.filter_cons, Ne.symm hi]
    · have h' : ofSize k l = a :: L := by simpa [ofSize, List.filter_cons, e] using h
      obtain ⟨l1, l2, h1, h2, h3⟩ := ofSize_cons h'
      refine ⟨(b, j) :: l1, l2, by rw [h1]; rfl, ?_, fun i hi => ?_⟩
      · simpa [ofSize, List.filter_cons, e] using h2
      · have := h3 i hi
        simp only [ofSize, List.cons_append, List.filter_cons] at this ⊢
        split <;> simp only [List.map_cons, this]

section
variable {t R : W} {m : Bytes} {lo hi : Nat} {free used : List Cell}

/-- A cell lies between lo and hi. -/
theorem Heap.inside (H : Heap t R m lo hi free used) {c : Cell} (hc : c ∈ used ++ free) : lo ≤ c.1.toNat ∧ c.1.toNat + size c.2 ≤ hi := by
  obtain ⟨h1, h2, h3, h4⟩ := H.cell c hc
  by_cases e : wd m (R + 128) = 0
  · obtain ⟨u, f, _⟩ := H.first e; subst u; subst f; simp at hc
  · exact ⟨Nat.le_trans (H.next e).2.1 h3, h4⟩

/-- The words of the record, and that of the thread, are the same in m'; so are the first words of the free cells: then the record is in order in m' too. -/
theorem Heap.same {m' : Bytes} (H : Heap t R m lo hi free used) (h0 : wd m' (t + 8) = R)
    (h1 : ∀ i, 16 ≤ i → i ≤ 107 → wd m' (R + BitVec.ofNat 64 (8 * i)) = wd m (R + BitVec.ofNat 64 (8 * i)))
    (h2 : ∀ c ∈ free, wd m' c.1 = wd m c.1) : Heap t R m' lo hi free used := by
  have e1 : wd m' (R + 128) = wd m (R + 128) := h1 16 (by omega) (by omega)
  have e2 : wd m' (R + 136) = wd m (R + 136) := h1 17 (by omega) (by omega)
  have e3 : wd m' (R + 144) = wd m (R + 144) := h1 18 (by omega) (by omega)
  exact {
    found := h0, bounds := H.bounds, room := H.room, record := H.record, thread := H.thread, other := H.other, pair := H.pair
    first := by rw [e1]; exact H.first
    next := by rw [e1, e2]; exact H.next
    cell := by rw [e1]; exact H.cell
    off := by rw [e3]; exact H.off
    chain := by
      rw [e3]; intro h k k1 k2
      have := h1 (18 + k) (by omega) (by omega)
      rw [show 8 * (18 + k) = 144 + 8 * k by omega] at this
      rw [this]
      exact (H.chain h k k1 k2).congr fun a ha => h2 (a, k) (ofSize_mem.1 ha) }

/-- The program may write in the cells it uses, and anywhere outside the memory of the cells and the record. -/
theorem Heap.write {m' : Bytes} (H : Heap t R m lo hi free used)
    (h : ∀ x : W, (∀ c ∈ used, ¬ c.has x) → (lo ≤ x.toNat ∧ x.toNat < hi ∨ R.toNat + 128 ≤ x.toNat ∧ x.toNat < R.toNat + 864 ∨
      t.toNat + 8 ≤ x.toNat ∧ x.toNat < t.toNat + 16) → m' x = m x) : Heap t R m' lo hi free used := by
  have out : ∀ x : W, ¬ (lo ≤ x.toNat ∧ x.toNat < hi) → ∀ c ∈ used, ¬ c.has x := fun x hx c hc ⟨h1, h2⟩ => by
    have := H.inside (List.mem_append_left free hc); omega
  have r := H.record; have th := H.thread; have ro := H.room
  refine H.same ?_ ?_ ?_
  · refine (wd_congr fun x hx => h x (out x ?_) (.inr (.inr ?_))).trans H.found <;> bv_omega
  · intro i i1 i2
    refine wd_congr fun x hx => h x (out x ?_) (.inr (.inl ?_)) <;> bv_omega
  · intro c hc
    have i1 := H.inside (List.mem_append_right used hc)
    have := size_ge (H.cell c (List.mem_append_right used hc)).1
    have b := H.bounds
    refine wd_congr fun x hx => h x (fun d hd ⟨h1, h2⟩ => ?_) (.inl ?_)
    · rcases (List.pairwise_append.1 H.pair).2.2 d hd c hc with a | a <;> bv_omega
    · bv_omega

/-- What comes of a word written into the record. -/
theorem Heap.set (H : Heap t R m lo hi free used) {i : Nat} (i1 : 16 ≤ i) (i2 : i ≤ 107) (v : W) {a : W} (ha : a = R + BitVec.ofNat 64 (8 * i)) :
    wd (st8 m a v) (t + 8) = R ∧ (∀ j, 16 ≤ j → j ≤ 107 → wd (st8 m a v) (R + BitVec.ofNat 64 (8 * j)) = if j = i then v else wd m (R + BitVec.ofNat 64 (8 * j))) ∧
      ∀ x : W, lo ≤ x.toNat → x.toNat < hi → st8 m a v x = m x := by
  subst ha
  have r := H.record; have ro := H.room; have o := H.other
  refine ⟨?_, fun j j1 j2 => ?_, fun x x1 x2 => ?_⟩
  · rw [wd_other _ _ _ _ (by bv_omega) (by bv_omega)]; exact H.found
  · split
    · rename_i e; subst e; exact wd_same _ _ _
    · exact wd_other _ _ _ _ (by bv_omega) (by bv_omega)
  · exact st8_out (by bv_omega)

/-- The first word of a cell, if the memory between lo and hi is the same. -/
theorem Heap.word {m' : Bytes} (H : Heap t R m lo hi free used) (h : ∀ x : W, lo ≤ x.toNat → x.toNat < hi → m' x = m x) {c : Cell} (hc : c ∈ used ++ free) : wd m' c.1 = wd m c.1 := by
  have i1 := H.inside hc
  have := size_ge (H.cell c hc).1
  have b := H.bounds
  exact wd_congr fun x hx => h x (by bv_omega) (by bv_omega)
theorem Heap.keeps {m' : Bytes} (H : Heap t R m lo hi free used) (h : ∀ x : W, lo ≤ x.toNat → x.toNat < hi → m' x = m x) : ∀ c ∈ used, ∀ x, c.has x → m' x = m x :=
  fun c hc x hx => by have := H.inside (List.mem_append_left free hc); have b := H.bounds; unfold Cell.has at hx; exact h x (by omega) (by omega)

/-- A cell of the size k is taken: it lies apart from every cell in use, those keep what they hold, and the record stays in order. -/
theorem take_new (H : Heap t R m lo hi free used) {k : Nat} (k1 : 1 ≤ k) (k2 : k ≤ 89) {a : W} {m' : Bytes}
    (e : take t m (BitVec.ofNat 64 (size k)) (BitVec.ofNat 64 (144 + 8 * k)) = some (a, m')) :
    (∃ free', Heap t R m' lo hi free' ((a, k) :: used)) ∧ (∀ c ∈ used, Apart (a, k) c) ∧ (∀ c ∈ used, ∀ x, c.has x → m' x = m x) := by
  suffices h : (∃ free', Heap t R m' lo hi free' ((a, k) :: used)) ∧ (∀ c ∈ used, ∀ x, c.has x → m' x = m x) by
    obtain ⟨⟨f, G⟩, h2⟩ := h
    refine ⟨⟨f, G⟩, fun c hc => ?_, h2⟩
    have := G.pair
    rw [List.cons_append, List.pairwise_cons] at this
    exact this.1 c (List.mem_append_left _ hc)
  have sz := size_ge k1; have sl := size_lt k2
  unfold take at e
  simp only [H.found] at e
  split at e
  · rename_i hl
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have ch := H.chain hl.1 k k1 k2
    cases hf : ofSize k free with
    | nil => rw [hf] at ch; exact absurd ch hl.2
    | cons b L =>
      rw [hf] at ch
      obtain ⟨c1, c2, c3⟩ := ch
      rw [e1] at c1 e2
      subst c1
      obtain ⟨l1, l2, f1, f2, f3⟩ := ofSize_cons hf
      obtain ⟨s1, s2, s3⟩ := H.set (i := 18 + k) (by omega) (by omega) (wd m a) (a := R + BitVec.ofNat 64 (144 + 8 * k)) (by congr 2; omega)
      rw [e2] at s1 s2 s3
      have p : ((a, k) :: used ++ (l1 ++ l2)).Perm (used ++ free) := by
        rw [f1]
        exact ((List.perm_middle.append_left used).trans List.perm_middle).symm
      have w : ∀ c ∈ used ++ free, wd m' c.1 = wd m c.1 := fun c hc => H.word s3 hc
      have r1 : wd m' (R + 128) = wd m (R + 128) := s2 16 (by omega) (by omega) |>.trans (by rw [ite_eq_right (by omega)]; rfl)
      have r2 : wd m' (R + 136) = wd m (R + 136) := s2 17 (by omega) (by omega) |>.trans (by rw [ite_eq_right (by omega)]; rfl)
      have r3 : wd m' (R + 144) = wd m (R + 144) := s2 18 (by omega) (by omega) |>.trans (by rw [ite_eq_right (by omega)]; rfl)
      refine ⟨⟨l1 ++ l2, ?_⟩, H.keeps s3⟩
      exact {
        found := s1, bounds := H.bounds, room := H.room, record := H.record, thread := H.thread, other := H.other
        first := by
          rw [r1]; intro h
          have := (H.first h).2.1
          rw [f1] at this; simp at this
        next := by rw [r1, r2]; exact H.next
        cell := by rw [r1]; exact fun c hc => H.cell c (p.mem_iff.1 hc)
        pair := (p.pairwise_iff fun a => a.symm).2 H.pair
        off := by rw [r3]; exact fun h => absurd h hl.1
        chain := by
          intro _ j j1 j2
          have := s2 (18 + j) (by omega) (by omega)
          rw [show 8 * (18 + j) = 144 + 8 * j by omega] at this
          rw [this]
          by_cases hj : j = k
          · subst hj
            rw [ite_eq_left rfl, f2]
            refine c3.congr fun b hb => w (b, j) (List.mem_append_right _ (ofSize_mem.1 ?_))
            rw [hf]; exact .tail _ hb
          · rw [ite_eq_right (by omega), f3 j hj]
            exact (H.chain hl.1 j j1 j2).congr fun b hb => w (b, j) (List.mem_append_right _ (ofSize_mem.1 hb)) }
  · have : ∃ (q : W) (m1 : Bytes), (if (q - wd m1 (R + 136)).ult (BitVec.ofNat 64 (size k)) then none else some (q - BitVec.ofNat 64 (size k), st8 m1 (R + 128) (q - BitVec.ofNat 64 (size k)))) = some (a, m') ∧
        wd m1 (t + 8) = R ∧ (wd m1 (R + 136)).toNat = lo ∧ (∀ j, 18 ≤ j → j ≤ 107 → wd m1 (R + BitVec.ofNat 64 (8 * j)) = wd m (R + BitVec.ofNat 64 (8 * j))) ∧
        (∀ x : W, lo ≤ x.toNat → x.toNat < hi → m1 x = m x) ∧ lo ≤ q.toNat ∧ q.toNat ≤ hi ∧ ∀ c ∈ used ++ free, q.toNat ≤ c.1.toNat := by
      by_cases hp : wd m (R + 128) = 0
      · simp only [hp, ite_true] at e
        obtain ⟨u, f, l0, h0⟩ := H.first hp
        obtain ⟨s1, s2, s3⟩ := H.set (i := 17) (by omega) (by omega) (lowest R) (a := R + 136) rfl
        refine ⟨_, _, e, s1, by rw [show wd _ (R + 136) = lowest R from wd_same _ _ _]; exact l0.symm, fun j j1 j2 => (s2 j (by omega) j2).trans (by rw [ite_eq_right (by omega)]), s3, ?_, ?_, ?_⟩
        · rw [← h0]; exact H.bounds.2.1
        · rw [h0]; exact Nat.le_refl _
        · subst u; subst f; simp
      · simp only [hp, ite_false] at e
        obtain ⟨n1, n2, n3⟩ := H.next hp
        exact ⟨_, _, e, H.found, n1, fun _ _ _ => rfl, fun _ _ _ => rfl, n2, n3, fun c hc => (H.cell c hc).2.2.1⟩
    obtain ⟨q, m1, e, a1, a2, a3, a4, a5, a6, a7⟩ := this
    split at e
    · cases e
    · rename_i hu
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rw [e1] at e2
      have b := H.bounds; have r := H.record; have ro := H.room; have o := H.other
      have hs : (BitVec.ofNat 64 (size k)).toNat = size k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have ea : a.toNat + size k = q.toNat ∧ lo ≤ a.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq, hs] at hu
        rw [← e1]
        have e3 : (q - wd m1 (R + 136)).toNat = q.toNat - lo := by bv_omega
        rw [e3] at hu
        have e4 : (q - BitVec.ofNat 64 (size k)).toNat = q.toNat - size k := by rw [BitVec.toNat_sub, hs]; omega
        omega
      have r0 : wd m' (t + 8) = R := by rw [← e2, wd_other _ _ _ _ (by bv_omega) (by bv_omega)]; exact a1
      have r1 : wd m' (R + 128) = a := by rw [← e2]; exact wd_same _ _ _
      have r2 : (wd m' (R + 136)).toNat = lo := by rw [← e2, wd_other _ _ _ _ (by bv_omega) (by bv_omega)]; exact a2
      have r3 : ∀ j, 18 ≤ j → j ≤ 107 → wd m' (R + BitVec.ofNat 64 (8 * j)) = wd m (R + BitVec.ofNat 64 (8 * j)) := fun j j1 j2 => by
        rw [← e2, wd_other _ _ _ _ (by bv_omega) (by bv_omega)]; exact a3 j j1 j2
      have r4 : ∀ x : W, lo ≤ x.toNat → x.toNat < hi → m' x = m x := fun x x1 x2 => by
        rw [← e2, st8_out (by bv_omega)]; exact a4 x x1 x2
      have r5 : wd m' (R + 144) = wd m (R + 144) := r3 18 (by omega) (by omega)
      refine ⟨⟨free, ?_⟩, H.keeps r4⟩
      exact {
        found := r0, bounds := b, room := ro, record := r, thread := H.thread, other := o
        first := by rw [r1]; intro h; rw [h] at ea; simp at ea; omega
        next := by rw [r1, r2]; exact fun _ => ⟨rfl, ea.2, by omega⟩
        cell := by
          rw [r1]; intro c hc
          rcases List.mem_cons.1 hc with h | h
          · subst h; exact ⟨k1, k2, Nat.le_refl _, by simp only; omega⟩
          · have := H.cell c h; have := a7 c h; exact ⟨by omega, by omega, by omega, by omega⟩
        pair := by
          rw [List.cons_append, List.pairwise_cons]
          exact ⟨fun c hc => .inl (by have := a7 c hc; simp only; omega), H.pair⟩
        off := by rw [r5]; exact H.off
        chain := by
          rw [r5]; intro h j j1 j2
          have := r3 (18 + j) (by omega) (by omega)
          rw [show 8 * (18 + j) = 144 + 8 * j by omega] at this
          rw [this]
          exact (H.chain h j j1 j2).congr fun b hb => H.word r4 (c := (b, j)) (List.mem_append_right _ (ofSize_mem.1 hb)) }

/-- A cell in use is given back: the others keep what they hold, and the record stays in order. -/
theorem give_back {a : W} {k : Nat} (H : Heap t R m lo hi free ((a, k) :: used)) :
    (∃ free', Heap t R (give t m a (BitVec.ofNat 64 (144 + 8 * k))) lo hi free' used) ∧
      ∀ c ∈ used, ∀ x, c.has x → give t m a (BitVec.ofNat 64 (144 + 8 * k)) x = m x := by
  have b := H.bounds; have r := H.record; have ro := H.room; have o := H.other; have th := H.thread
  have ca := H.cell (a, k) (by simp); have ia := H.inside (c := (a, k)) (by simp)
  simp only at ca ia
  have sz := size_ge ca.1
  have pr := H.pair
  rw [List.cons_append, List.pairwise_cons] at pr
  -- the lists made ready
  obtain ⟨m1, d1, d2, d3, d4, d5, d6, d7⟩ : ∃ m1, (if wd m (R + 144) = 0 then st8 (zeros m (R + 152) 712) (R + 144) 1 else m) = m1 ∧
      wd m1 (t + 8) = R ∧ wd m1 (R + 128) = wd m (R + 128) ∧ wd m1 (R + 136) = wd m (R + 136) ∧ wd m1 (R + 144) ≠ 0 ∧
      (∀ j, 1 ≤ j → j ≤ 89 → Chain m1 (wd m1 (R + BitVec.ofNat 64 (144 + 8 * j))) (ofSize j free)) ∧ (∀ x : W, lo ≤ x.toNat → x.toNat < hi → m1 x = m x) := by
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i h0
      have z : ∀ x : W, 712 ≤ (x - (R + 152)).toNat → 8 ≤ (x - (R + 144)).toNat → st8 (zeros m (R + 152) 712) (R + 144) 1 x = m x := fun x x1 x2 => by
        rw [st8_out x2]; simp only [zeros, show ¬ (x - (R + 152)).toNat < 712 by omega, ite_false]
      refine ⟨(wd_congr fun x hx => z x (by bv_omega) (by bv_omega)).trans H.found, wd_congr fun x hx => z x (by bv_omega) (by bv_omega),
        wd_congr fun x hx => z x (by bv_omega) (by bv_omega), by rw [wd_same]; decide, fun j j1 j2 => ?_, fun x x1 x2 => z x (by bv_omega) (by bv_omega)⟩
      rw [H.off h0, wd_other _ _ _ _ (by bv_omega) (by bv_omega), wd_zeros _ _ _ _ (by decide) (by bv_omega)]
      rfl
    · rename_i h0
      exact ⟨H.found, rfl, rfl, h0, fun j j1 j2 => H.chain h0 j j1 j2, fun _ _ _ => rfl⟩
  have eg : give t m a (BitVec.ofNat 64 (144 + 8 * k)) = st8 (st8 m1 a (wd m1 (R + BitVec.ofNat 64 (144 + 8 * k)))) (R + BitVec.ofNat 64 (144 + 8 * k)) a := by
    unfold give; simp only [H.found]; rw [d1]
  rw [eg]
  generalize hm : st8 (st8 m1 a (wd m1 (R + BitVec.ofNat 64 (144 + 8 * k)))) (R + BitVec.ofNat 64 (144 + 8 * k)) a = m'
  have g1 : ∀ w : W, (8 ≤ (w - a).toNat ∧ (w - a).toNat ≤ 2 ^ 64 - 8) → 8 ≤ (w - (R + BitVec.ofNat 64 (144 + 8 * k))).toNat → (w - (R + BitVec.ofNat 64 (144 + 8 * k))).toNat ≤ 2 ^ 64 - 8 →
      wd m' w = wd m1 w := fun w w1 w2 w3 => by rw [← hm, wd_other _ _ _ _ w2 w3, wd_other _ _ _ _ w1.1 w1.2]
  have g2 : ∀ x : W, lo ≤ x.toNat → x.toNat < hi → ¬ Cell.has (a, k) x → m' x = m x := fun x x1 x2 x3 => by
    unfold Cell.has at x3; simp only at x3
    rw [← hm, st8_out (by bv_omega), st8_out (by bv_omega)]; exact d7 x x1 x2
  have g3 : ∀ c : Cell, c ∈ used ++ free → wd m' c.1 = wd m1 c.1 := fun c hc => by
    have i := H.inside (c := c) (List.mem_cons_of_mem _ hc); have s := size_ge (H.cell c (List.mem_cons_of_mem _ hc)).1
    have p := pr.1 c hc; unfold Apart at p; simp only at p
    rcases p with p | p <;> exact g1 _ (by bv_omega) (by bv_omega) (by bv_omega)
  have l0 : wd m' (R + BitVec.ofNat 64 (144 + 8 * k)) = a := by rw [← hm]; exact wd_same _ _ _
  have l1 : wd m' a = wd m1 (R + BitVec.ofNat 64 (144 + 8 * k)) := by rw [← hm, wd_other _ _ _ _ (by bv_omega) (by bv_omega)]; exact wd_same _ _ _
  have r1 : wd m' (R + 128) = wd m (R + 128) := (g1 _ (by bv_omega) (by bv_omega) (by bv_omega)).trans d3
  have r2 : wd m' (R + 136) = wd m (R + 136) := (g1 _ (by bv_omega) (by bv_omega) (by bv_omega)).trans d4
  have r3 : wd m' (R + 144) = wd m1 (R + 144) := g1 _ (by bv_omega) (by bv_omega) (by bv_omega)
  have p : (used ++ (a, k) :: free).Perm ((a, k) :: used ++ free) := List.perm_middle
  refine ⟨⟨(a, k) :: free, ?_⟩, fun c hc x hx => ?_⟩
  · exact {
      found := (g1 _ (by bv_omega) (by bv_omega) (by bv_omega)).trans d2, bounds := b, room := ro, record := r, thread := th, other := o
      first := by rw [r1]; intro h; have := (H.first h).1; simp at this
      next := by rw [r1, r2]; exact H.next
      cell := by rw [r1]; exact fun c hc => H.cell c (p.mem_iff.1 hc)
      pair := (p.pairwise_iff fun a => a.symm).2 H.pair
      off := by rw [r3]; exact fun h => absurd h d5
      chain := by
        intro _ j j1 j2
        have old : ∀ L, (∀ b ∈ L, (b, j) ∈ free) → ∀ h, Chain m1 h L → Chain m' h L := fun L hL h c =>
          c.congr fun b hb => g3 (b, j) (List.mem_append_right _ (hL b hb))
        by_cases hj : j = k
        · subst hj
          rw [l0, show ofSize j ((a, j) :: free) = a :: ofSize j free by simp [ofSize]]
          refine ⟨rfl, fun h => by rw [h] at ia; simp at ia; omega, ?_⟩
          rw [l1]
          exact old _ (fun b hb => ofSize_mem.1 hb) _ (d6 j j1 j2)
        · rw [show ofSize j ((a, k) :: free) = ofSize j free by simp [ofSize, List.filter_cons, Ne.symm hj], g1 _ (by bv_omega) (by bv_omega) (by bv_omega)]
          exact old _ (fun b hb => ofSize_mem.1 hb) _ (d6 j j1 j2) }
  · have i := H.inside (c := c) (List.mem_cons_of_mem _ (List.mem_append_left _ hc))
    have p := pr.1 c (List.mem_append_left _ hc)
    unfold Cell.has at hx
    refine g2 x (by omega) (by omega) fun hy => ?_
    unfold Cell.has at hy; unfold Apart at p; simp only at hy p; omega
end

end Ki.Vec
