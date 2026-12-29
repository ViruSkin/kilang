import Ki.Code.Walk
/-!
What `arr-new`, `arr-free`, `arr-grow` and `arr-fill` come to, for a program whose record is in order (`Heap`): a new array lies apart from every cell in use, an array that grows
keeps its elements and nothing else is changed, and `arr-fill` makes the elements after one copies of it. That the pieces do what `newArr`, `freeArr`, `growArr` and `fillArr` say is
shown in `Heap*.lean` and `Grow*.lean`.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-! ### Copies -/

theorem copy_last : ∀ (n : Nat) (m : Bytes) (d s : W), copyN m d s (n + 1) = st1 (copyN m d s n) (d + BitVec.ofNat 64 n) (copyN m d s n (s + BitVec.ofNat 64 n))
  | 0, m, d, s => by simp [copyN]
  | n + 1, m, d, s => by
    show copyN (st1 m d (m s)) (d + 1) (s + 1) (n + 1) = _
    rw [copy_last n]
    rw [show d + 1 + BitVec.ofNat 64 n = d + BitVec.ofNat 64 (n + 1) by bv_omega, show s + 1 + BitVec.ofNat 64 n = s + BitVec.ofNat 64 (n + 1) by bv_omega]
    rfl

/-- From one place to another that does not reach into it. -/
theorem copy_apart (m : Bytes) (d s : W) : ∀ (n : Nat), n < 2 ^ 63 → (∀ i < n, n ≤ (s + BitVec.ofNat 64 i - d).toNat) →
    ∀ q, copyN m d s n q = if (q - d).toNat < n then m (s + (q - d)) else m q := by
  intro n
  induction n with
  | zero => intro _ _ q; simp [copyN]
  | succ n ih =>
    intro hn h q
    have ih := ih (by omega) (fun i hi => Nat.le_of_succ_le (h i (by omega)))
    rw [copy_last, st1]
    by_cases e : q = d + BitVec.ofNat 64 n
    · have e1 : (q - d).toNat = n := by subst e; bv_omega
      have e2 : q - d = BitVec.ofNat 64 n := by subst e; bv_omega
      rw [ite_eq_left e, ite_eq_left (by omega), ih, ite_eq_right (by have := h n (by omega); omega), e2]
    · have e1 : (q - d).toNat ≠ n := fun e1 => e (by bv_omega)
      rw [ite_eq_right e, ih]
      by_cases e2 : (q - d).toNat < n
      · rw [ite_eq_left e2, ite_eq_left (by omega)]
      · rw [ite_eq_right e2, ite_eq_right (by omega)]

/-- From a place to the one w bytes on: what stands in the first w bytes is repeated. -/
theorem copy_over (m : Bytes) (s : W) (w : Nat) (hw : 0 < w) (hw' : w < 2 ^ 62) : ∀ (n : Nat), n < 2 ^ 63 →
    ∀ q, copyN m (s + BitVec.ofNat 64 w) s n q = if (q - s).toNat < w + n then m (s + BitVec.ofNat 64 ((q - s).toNat % w)) else m q := by
  intro n
  induction n with
  | zero =>
    intro _ q
    simp only [copyN, Nat.add_zero]
    split
    · rename_i h; rw [Nat.mod_eq_of_lt h]; congr 1; bv_omega
    · rfl
  | succ n ih =>
    intro hn q
    have ih := ih (by omega)
    rw [copy_last, st1]
    by_cases e : q = s + BitVec.ofNat 64 w + BitVec.ofNat 64 n
    · have e1 : (q - s).toNat = w + n := by subst e; bv_omega
      rw [ite_eq_left e, ite_eq_left (by omega), ih, e1]
      have e2 : (s + BitVec.ofNat 64 n - s).toNat = n := by bv_omega
      rw [ite_eq_left (by omega), e2, Nat.add_mod_left]
    · have e1 : (q - s).toNat ≠ w + n := fun e1 => e (by bv_omega)
      rw [ite_eq_right e, ih]
      by_cases e2 : (q - s).toNat < w + n
      · rw [ite_eq_left e2, ite_eq_left (by omega)]
      · rw [ite_eq_right e2, ite_eq_right (by omega)]

/-- `arr-fill`: of an array of n elements of z bytes at a, whose first i + 1 were written, byte b of every element from number i on is that of number i; nothing else is changed. -/
theorem fill_copies {m : Bytes} {a i z : W} {n : Nat} (hn : (wd m a).toNat = n) (hi : i.toNat < n) (hz : 0 < z.toNat) (small : n * z.toNat < 2 ^ 62) :
    (∀ j b, i.toNat ≤ j → j < n → b < z.toNat → fillArr m a i z (a + 8 + BitVec.ofNat 64 (j * z.toNat + b)) = m (a + 8 + BitVec.ofNat 64 (i.toNat * z.toNat + b))) ∧
      ∀ q : W, ¬ (8 + i.toNat * z.toNat ≤ (q - a).toNat ∧ (q - a).toNat < 8 + n * z.toNat) → fillArr m a i z q = m q := by
  have lt : i.ult (wd m a) = true := by simp only [BitVec.ult, hn, decide_eq_true_eq]; exact hi
  have z1 : z.toNat ≤ n * z.toNat := Nat.le_mul_of_pos_left _ (by omega)
  have n1 : n ≤ n * z.toNat := Nat.le_mul_of_pos_right _ hz
  -- the elements after number i, in bytes
  obtain ⟨r, hr⟩ : ∃ r, n = i.toNat + 1 + r := ⟨n - (i.toNat + 1), by omega⟩
  have split : n * z.toNat = i.toNat * z.toNat + z.toNat + r * z.toNat := by rw [hr, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have c1 : (wd m a - 1 - i).toNat = r := by bv_omega
  have cnt : ((wd m a - 1 - i) * z).toNat = r * z.toNat := by rw [BitVec.toNat_mul, c1]; exact Nat.mod_eq_of_lt (by omega)
  have iz : (i * z).toNat = i.toNat * z.toNat := by rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have ez : z = BitVec.ofNat 64 z.toNat := by simp
  have F : ∀ q, fillArr m a i z q = if (q - (a + i * z + 8)).toNat < z.toNat + r * z.toNat then m (a + i * z + 8 + BitVec.ofNat 64 ((q - (a + i * z + 8)).toNat % z.toNat)) else m q := by
    intro q
    unfold fillArr
    rw [ite_eq_left lt, cnt]
    have := copy_over m (a + i * z + 8) z.toNat hz (by omega) (r * z.toNat) (by omega) q
    rwa [← ez] at this
  generalize hp : i * z = p at iz F
  generalize i.toNat * z.toNat = e at *
  refine ⟨fun j b hj hj' hb => ?_, fun q hq => ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, j = i.toNat + u := ⟨j - i.toNat, by omega⟩
    have ej : j * z.toNat = i.toNat * z.toNat + u * z.toNat := by rw [hu, Nat.add_mul]
    have ur : u * z.toNat ≤ r * z.toNat := Nat.mul_le_mul_right _ (by omega)
    have en : i.toNat * z.toNat = e := by
      have := congrArg BitVec.toNat hp
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt] at this
      · omega
      · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)) (by omega)
    rw [en] at ej
    have o : (a + 8 + BitVec.ofNat 64 (j * z.toNat + b) - (a + p + 8)).toNat = u * z.toNat + b := by rw [ej]; generalize u * z.toNat = v at *; generalize r * z.toNat = w at *; bv_omega
    rw [F, o, ite_eq_left (by omega), Nat.mul_comm u, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    congr 1; bv_omega
  · rw [F]
    generalize r * z.toNat = w at *
    rw [ite_eq_right (by bv_omega)]

/-! ### The heap -/
section
variable {t R : W} {m : Bytes} {lo hi : Nat} {free used : List Cell}

/-- The order in which the cells in use are named does not matter. -/
theorem Heap.perm {used' : List Cell} (H : Heap t R m lo hi free used) (p : used.Perm used') : Heap t R m lo hi free used' :=
  { H with
    first := fun h => by obtain ⟨h1, h2⟩ := H.first h; subst h1; exact ⟨List.nil_perm.mp p, h2⟩
    cell := fun c hc => H.cell c ((p.append_right free).mem_iff.mpr hc)
    pair := H.pair.perm (p.append_right free) Apart.symm }

/-- Giving back writes only into the first word of the cell and into the record. -/
theorem give_far {a l x : W} (found : wd m (t + 8) = R) (room : R.toNat + 864 < 2 ^ 64) (hl : 144 ≤ l.toNat ∧ l.toNat ≤ 856) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (h1 : ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8)) (h2 : ¬ (R.toNat + 128 ≤ x.toNat ∧ x.toNat < R.toNat + 864)) : give t m a l x = m x := by
  rw [give_eq, found, st8_out (by bv_omega), st8_out (by bv_omega)]
  unfold ready
  split
  · rw [st8_out (by bv_omega)]
    simp only [zeros, show ¬ (x - (R + 152)).toNat < 712 by bv_omega, ite_false]
  · rfl

/-- Taking a cell writes only into the record. -/
theorem take_far {k : Nat} (H : Heap t R m lo hi free used) (k2 : k ≤ 89) {c a : W} {m' : Bytes} (e : take t m c (BitVec.ofNat 64 (144 + 8 * k)) = some (a, m')) {x : W}
    (h : ¬ (R.toNat + 128 ≤ x.toNat ∧ x.toNat < R.toNat + 864)) : m' x = m x := by
  have ro := H.room
  have f : ∀ (n : Bytes) (l v : W), 128 ≤ l.toNat → l.toNat ≤ 856 → st8 n (R + l) v x = n x := fun n l v h1 h2 => st8_out (by bv_omega)
  have hk : (BitVec.ofNat 64 (144 + 8 * k)).toNat = 144 + 8 * k := by simp only [BitVec.toNat_ofNat]; omega
  unfold take at e
  simp only [H.found] at e
  split at e
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.2]; exact f _ _ _ (by omega) (by omega)
  · by_cases q : ((if wd m (R + 128) = 0 then highest R else wd m (R + 128)) - wd (if wd m (R + 128) = 0 then st8 m (R + 136) (lowest R) else m) (R + 136)).ult c = true
    · rw [ite_eq_left q] at e; cases e
    · rw [ite_eq_right q] at e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.2, f _ _ _ (by decide) (by decide)]
      split
      · exact f _ _ _ (by decide) (by decide)
      · rfl

/-- A new array: its cell has room for it, lies apart from every cell in use, and those keep what they hold. -/
theorem new_array (H : Heap t R m lo hi free used) {n s a : W} {m' : Bytes} (hs : s.toNat < 2 ^ 26) (e : newArr t m n s = some (a, m')) :
    ∃ k, max n.toNat 1 * s.toNat + 8 ≤ size k ∧ (∃ x, fit n s = some x ∧ x.2 = BitVec.ofNat 64 (144 + 8 * k)) ∧
      (∃ free', Heap t R m' lo hi free' ((a, k) :: used)) ∧ (∀ c ∈ used, Apart (a, k) c) ∧ ∀ c ∈ used, ∀ x, c.has x → m' x = m x := by
  unfold newArr at e
  cases f : fit n s with
  | none => rw [f] at e; cases e
  | some x =>
    obtain ⟨c, l⟩ := x
    rw [f, Option.bind_some] at e
    obtain ⟨k, k1, k2, c1, l1, r⟩ := fit_size hs f
    simp only [c1, l1] at e
    exact ⟨k, r, ⟨_, rfl, l1⟩, take_new H k1 k2 e⟩

/-- An array given back, by the length that stands in it: the cells in use keep what they hold, and its cell may be taken again. -/
theorem free_array {a s : W} {k : Nat} (H : Heap t R m lo hi free ((a, k) :: used)) (hk : ∃ x, fit (wd m a) s = some x ∧ x.2 = BitVec.ofNat 64 (144 + 8 * k)) :
    ∃ m', freeArr t m a s = some m' ∧ (∃ free', Heap t R m' lo hi free' used) ∧ ∀ c ∈ used, ∀ x, c.has x → m' x = m x := by
  obtain ⟨x, f, l⟩ := hk
  refine ⟨_, by unfold freeArr; rw [f]; rfl, ?_⟩
  simp only [l]
  exact give_back H

/-- The word at p lies in cells in use, or away from the memory of the cells and from the record. -/
def Place (t R : W) (lo hi : Nat) (used : List Cell) (p : W) : Prop := p.toNat + 8 ≤ 2 ^ 64 ∧ ∀ x : W, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 →
  (∃ c ∈ used, c.has x) ∨ ¬ (lo ≤ x.toNat ∧ x.toNat < hi ∨ R.toNat + 128 ≤ x.toNat ∧ x.toNat < R.toNat + 864 ∨ t.toNat + 8 ≤ x.toNat ∧ x.toNat < t.toNat + 16)

theorem wd_eq {m m' : Bytes} {a : W} (ha : a.toNat + 8 ≤ 2 ^ 64) (h : ∀ x : W, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → m' x = m x) : wd m' a = wd m a :=
  wd_congr fun x hx => h x (by bv_omega) (by bv_omega)
theorem st8_far {m : Bytes} {a x q : W} (ha : a.toNat + 8 ≤ 2 ^ 64) (h : ¬ (a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + 8)) : st8 m a x q = m q := st8_out (by bv_omega)

/-- An array that is to have n elements: the word at p leads to it, `used` are the other cells in use. If the program is not stopped, then after it the record is in order; the
word at p leads to an array whose length is n, or which was as long already; its elements are those it had; the other cells keep what they hold, but for the word at p. -/
theorem grow_array {again : Bool} {p n s r : W} {k : Nat} {m' : Bytes} (H : Heap t R m lo hi free ((wd m p, k) :: used)) (hs : s.toNat < 2 ^ 26) (hp : Place t R lo hi used p)
    (hk : ∃ x, fit (wd m (wd m p)) s = some x ∧ x.2 = BitVec.ofNat 64 (144 + 8 * k)) (e : growArr again t m p n s = some (r, m')) :
    ∃ k' free', Heap t R m' lo hi free' ((wd m' p, k') :: used) ∧
      ((wd m (wd m p)).ult n = false ∧ r = 0 ∧ m' = m ∨ (wd m (wd m p)).ult n = true ∧ r = wd m (wd m p) + 1 ∧ wd m' (wd m' p) = n ∧ n.toNat * s.toNat + 8 ≤ size k' ∧
        ∀ i < (wd m (wd m p)).toNat * s.toNat, m' (wd m' p + 8 + BitVec.ofNat 64 i) = m (wd m p + 8 + BitVec.ofNat 64 i)) ∧
      (∀ c ∈ used, ∀ x, c.has x → ¬ (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8) → m' x = m x) ∧
      (if (wd m (wd m p)).ult n then ∃ x, fit n s = some x ∧ x.2 = BitVec.ofNat 64 (144 + 8 * k') else k' = k) ∧ k' ≤ 89 ∧
      ∀ x : W, ¬ (lo ≤ x.toNat ∧ x.toNat < hi) → ¬ (R.toNat + 128 ≤ x.toNat ∧ x.toNat < R.toNat + 864) → ¬ (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8) → m' x = m x := by
  obtain ⟨xo, fo, lo'⟩ := hk
  generalize ha : wd m p = a at *
  generalize ho : wd m a = o at *
  have cp := fit_count hs fo
  obtain ⟨ko, ko1, ko2, co, lo'', ro⟩ := fit_size (c := xo.1) (l := xo.2) hs (by rw [fo])
  have hc := H.cell (a, k) (by simp); have hi' := H.inside (c := (a, k)) (by simp); have b := H.bounds
  simp only at hc hi'
  have kk : ko = k := by rw [lo'] at lo''; have := congrArg BitVec.toNat lo''; simp only [BitVec.toNat_ofNat] at this; omega
  subst kk
  have ro' : o.toNat * s.toNat + 8 ≤ size ko := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) 8) ro
  have ap : ∀ c ∈ used, Apart (a, ko) c := by have := H.pair; rw [List.cons_append, List.pairwise_cons] at this; exact fun c hc => this.1 c (List.mem_append_left _ hc)
  unfold growArr at e
  simp only [ha, ho] at e
  cases h1 : o.ult n
  · rw [h1] at e
    simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    subst e2
    exact ⟨ko, free, by rw [ha]; exact H, .inl ⟨rfl, e1.symm, rfl⟩, fun _ _ _ _ _ => rfl, by simp, ko2, fun _ _ _ _ => rfl⟩
  rw [h1, ite_eq_left rfl, fo, Option.bind_some] at e
  cases fn : fit n s with
  | none => rw [fn] at e; cases e
  | some y =>
  rw [fn, Option.bind_some] at e
  obtain ⟨kn, kn1, kn2, cn, ln, rn⟩ := fit_size (c := y.1) (l := y.2) hs (by rw [fn])
  have rn' : n.toNat * s.toNat + 8 ≤ size kn := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) 8) rn
  -- the word at p is none of the bytes of the cell c, if that lies apart from the cells in use and between lo and hi
  have far : ∀ (a' : W) (k' : Nat), lo ≤ a'.toNat → a'.toNat + size k' ≤ hi → (∀ c ∈ used, Apart (a', k') c) → ∀ x : W, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 →
      ¬ (a'.toNat ≤ x.toNat ∧ x.toNat < a'.toNat + size k') := fun a' k' h1 h2 h3 x x1 x2 hx => by
    rcases hp.2 x x1 x2 with ⟨c, hc, c1, c2⟩ | h
    · have := h3 c hc; unfold Apart at this; simp only at this; omega
    · exact h (.inl (by omega))
  split at e
  · rename_i hl
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have kk : kn = ko := by rw [lo', ln] at hl; have := congrArg BitVec.toNat hl; simp only [BitVec.toNat_ofNat] at this; omega
    subst kk
    have s8 := size_ge kn1
    have out : ∀ x : W, ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8) → m' x = m x := fun x hx => by rw [← e2]; exact st8_far (by omega) hx
    have p' : wd m' p = a := (wd_eq hp.1 fun x x1 x2 => out x fun hx => far a kn hi'.1 hi'.2 ap x x1 x2 (by omega)).trans ha
    refine ⟨kn, free, ?_, .inr ⟨rfl, e1.symm, ?_, rn', ?_⟩, fun c hc x hx _ => out x fun hx' => ?_, by rw [ite_eq_left rfl]; exact ⟨y, rfl, ln⟩, kn2, fun x x1 _ _ => out x fun hx' => x1 (by omega)⟩
    · rw [p']
      exact H.write fun x hx _ => out x fun hx' => hx (a, kn) (.head _) (by unfold Cell.has; simp only; omega)
    · rw [p', ← e2]; exact wd_same _ _ _
    · intro i hi2; rw [p']; exact out _ (by bv_omega)
    · have := ap c hc; unfold Apart at this; unfold Cell.has at hx; simp only at this; omega
  · cases ft : take t m y.1 y.2 with
    | none => rw [ft] at e; cases e
    | some z =>
    obtain ⟨a2, m2⟩ := z
    rw [ft, Option.bind_some] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [cn, ln] at ft
    obtain ⟨⟨f2, H2⟩, ap2, same2⟩ := take_new H kn1 kn2 ft
    have i2 := H2.inside (c := (a2, kn)) (by simp)
    simp only at i2
    have aa := ap2 (a, ko) (.head _); unfold Apart at aa; simp only at aa
    have s8 := size_ge kn1; have s8' := size_ge ko1; have sl := size_lt kn2; have sl' := size_lt ko2
    -- does the array fit into the new cell
    have on : o.toNat * s.toNat + 8 ≤ size kn := by
      simp only [BitVec.ult, decide_eq_true_eq] at h1
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt h1)) 8) rn'
    rw [cp.1] at e2
    generalize hN : o.toNat * s.toNat + 8 = N at cp ro' on e2
    have C := copy_apart m2 a2 a N (by omega) (fun i hi => by bv_omega)
    generalize hm3 : copyN m2 a2 a N = m3 at C e2
    have C1 : ∀ x : W, ¬ (a2.toNat ≤ x.toNat ∧ x.toNat < a2.toNat + size kn) → m3 x = m2 x := fun x hx => by rw [C, ite_eq_right (by bv_omega)]
    have pf := far a2 kn i2.1 i2.2 (fun c hc => ap2 c (.tail _ hc))
    have po := far a ko hi'.1 hi'.2 ap
    generalize hm4 : st8 m3 p a2 = m4 at e2
    have C2 : ∀ x : W, ¬ (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8) → m4 x = m3 x := fun x hx => by rw [← hm4]; exact st8_far hp.1 hx
    -- the record after the copy and the new address
    have H4 : Heap t R m4 lo hi f2 ((a, ko) :: (a2, kn) :: used) := by
      have W : Heap t R m4 lo hi f2 ((a2, kn) :: (a, ko) :: used) := H2.write fun x hx hx' => by
        have n1 : ¬ (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8) := fun hh => by
          rcases hp.2 x hh.1 hh.2 with ⟨c, hc, h⟩ | h
          · exact hx c (.tail _ (.tail _ hc)) h
          · exact h hx'
        rw [C2 x n1]; exact C1 x fun h => hx (a2, kn) (.head _) h
      exact W.perm (.swap _ _ _)
    rw [lo'] at e2
    obtain ⟨⟨f5, H5⟩, same5⟩ := give_back H4
    have far5 : ∀ x : W, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → give t m4 a (BitVec.ofNat 64 (144 + 8 * ko)) x = m4 x := fun x x1 x2 => by
      rcases hp.2 x x1 x2 with ⟨c, hc, h⟩ | h
      · exact same5 c (.tail _ hc) x h
      · have rr := H.room
        exact give_far H4.found rr.1 (by simp only [BitVec.toNat_ofNat]; omega) (by omega) (fun h' => po x x1 x2 (by omega)) fun h' => h (.inr (.inl h'))
    generalize same6 : give t m4 a (BitVec.ofNat 64 (144 + 8 * ko)) = m5 at e2 H5 same5 far5
    -- the word at p after the old cell went back
    have p5 : wd m5 p = a2 := by
      have : wd m4 p = a2 := by rw [← hm4]; exact wd_same _ _ _
      exact (wd_eq hp.1 far5).trans this
    have last : (if again then wd m5 p else a2) = a2 := by cases again <;> simp [p5]
    rw [last] at e2
    have out : ∀ x : W, ¬ (a2.toNat ≤ x.toNat ∧ x.toNat < a2.toNat + 8) → m' x = m5 x := fun x hx => by rw [← e2]; exact st8_far (by omega) hx
    have p' : wd m' p = a2 := (wd_eq hp.1 fun x x1 x2 => out x fun hx => pf x x1 x2 (by omega)).trans p5
    refine ⟨kn, f5, ?_, .inr ⟨rfl, e1.symm, ?_, rn', ?_⟩, fun c hc x hx hxp => ?_, by rw [ite_eq_left rfl]; exact ⟨y, rfl, ln⟩, kn2, fun x x1 x2 x3 => ?_⟩
    · rw [p']
      exact H5.write fun x hx _ => out x fun hx' => hx (a2, kn) (.head _) (by unfold Cell.has; simp only; omega)
    · rw [p', ← e2]; exact wd_same _ _ _
    · intro i hi2
      rw [p', out _ (by bv_omega), same5 (a2, kn) (.head _) _ (by unfold Cell.has; simp only; bv_omega), C2 _ (fun h => pf _ h.1 h.2 (by bv_omega)), C, ite_eq_left (by bv_omega),
        show a + (a2 + 8 + BitVec.ofNat 64 i - a2) = a + 8 + BitVec.ofNat 64 i by bv_omega]
      exact same2 (a, ko) (.head _) _ (by unfold Cell.has; simp only; bv_omega)
    · have q1 := ap2 c (.tail _ hc); unfold Apart at q1; simp only at q1
      have hx' := hx; unfold Cell.has at hx'
      rw [out x (by omega), same5 c (.tail _ hc) x hx, C2 x hxp, C1 x (by omega)]
      exact same2 c (.tail _ hc) x hx
    · have rr := H.room
      rw [out x (by omega), ← same6, give_far H4.found rr.1 (by simp only [BitVec.toNat_ofNat]; omega) (by omega) (by omega) x2, C2 x x3, C1 x (by omega)]
      exact take_far H kn2 ft x2
end

end Ki.Vec
