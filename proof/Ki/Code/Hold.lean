import Ki.Code.Arrays
/-!
What the pieces for boxes and arrays write, and what the program must hold for that. `Asked` says what a piece is given: a size of the lists, or a cell that the program has in use. `Moved` says
which cells are in use after it. From these: the record stays in order, and **no byte is written but in the memory of the cells and in the record**, and, by `arr-grow`, in the word that leads to its array (`hold`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

inductive Cells where
  | take | give | new | fill | free | grow
  deriving DecidableEq

/-- Where in the record the list of the size k begins. -/
abbrev headAt (k : Nat) : W := BitVec.ofNat 64 (144 + 8 * k)

/-- What a piece does to the memory m, given a, b and c: its answer (0 if it has none) and the memory after, or none: there is no room, and the program stops. -/
def effect (again : Bool) (t : W) (m : Bytes) (a b c : W) : Cells → Option (W × Bytes)
  | .take => take t m a b
  | .give => some (0, give t m a b)
  | .new => newArr t m a b
  | .fill => some (0, fillArr m a b c)
  | .free => (freeArr t m a b).map fun m' => (0, m')
  | .grow => growArr again t m a b c

/-- What a program gives to a piece, if `used` are its cells in use. -/
def Asked (t R : W) (lo hi : Nat) (used : List Cell) (m : Bytes) (a b c : W) : Cells → Prop
  | .take => ∃ k, 1 ≤ k ∧ k ≤ 89 ∧ a = BitVec.ofNat 64 (size k) ∧ b = headAt k
  | .give => ∃ k, (a, k) ∈ used ∧ b = headAt k
  | .new => b.toNat < 2 ^ 26
  | .fill => ∃ k, (a, k) ∈ used ∧ b.toNat < (wd m a).toNat ∧ 0 < c.toNat ∧ (wd m a).toNat * c.toNat + 8 ≤ size k
  | .free => b.toNat < 2 ^ 26 ∧ ∃ k, (a, k) ∈ used ∧ ∃ x, fit (wd m a) b = some x ∧ x.2 = headAt k
  | .grow => c.toNat < 2 ^ 26 ∧ ∃ k rest, used.Perm ((wd m a, k) :: rest) ∧ Place t R lo hi rest a ∧ ∃ x, fit (wd m (wd m a)) c = some x ∧ x.2 = headAt k

/-- The cells in use after a piece: r is its answer, m' the memory after. -/
def Moved (m m' : Bytes) (r a b c : W) (used used' : List Cell) : Cells → Prop
  | .take => ∃ k, k ≤ 89 ∧ b = headAt k ∧ used' = (r, k) :: used
  | .give | .free => ∃ k, used.Perm ((a, k) :: used')
  | .new => ∃ k, k ≤ 89 ∧ (∃ x, fit a b = some x ∧ x.2 = headAt k) ∧ used' = (r, k) :: used
  | .fill => used' = used
  | .grow => ∃ k k' rest, used.Perm ((wd m a, k) :: rest) ∧ used' = (wd m' a, k') :: rest ∧ k' ≤ 89 ∧
      if (wd m (wd m a)).ult b then ∃ x, fit b c = some x ∧ x.2 = headAt k' else k' = k

theorem head_inj {j k : Nat} (hj : j ≤ 89) (hk : k ≤ 89) (h : headAt j = headAt k) : j = k := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this; omega

theorem copy_out (m : Bytes) (d s q : W) : ∀ n, ¬ (q - d).toNat < n → copyN m d s n q = m q
  | 0, _ => rfl
  | n + 1, h => by
    rw [copy_last, st1, ite_eq_right (fun e => h (by subst e; bv_omega))]
    exact copy_out m d s q n (by omega)

section
variable {t R : W} {m m' : Bytes} {lo hi : Nat} {free used used' : List Cell}

/-- The memory between the copy of an array that grows and the return of its old cell: the record is where it was. -/
theorem grow_mid {p n s : W} {k : Nat} {y z} (H : Heap t R m lo hi free ((wd m p, k) :: used)) (hs : s.toNat < 2 ^ 26) (hp : Place t R lo hi used p)
    (hk : ∃ x, fit (wd m (wd m p)) s = some x ∧ x.2 = headAt k) (lt : (wd m (wd m p)).ult n = true) (fy : fit n s = some y) (ft : take t m y.1 y.2 = some z) :
    wd (st8 (copyN z.2 z.1 (wd m p) (wd m (wd m p) * s + 8).toNat) p z.1) (t + 8) = R := by
  obtain ⟨x, fo, _⟩ := hk
  have cp := fit_count hs fo
  obtain ⟨kn, kn1, kn2, cn, ln, rn⟩ := fit_size (c := y.1) (l := y.2) hs (by rw [fy])
  obtain ⟨a2, m2⟩ := z
  rw [cn, ln] at ft
  obtain ⟨⟨f2, H2⟩, _, _⟩ := take_new H kn1 kn2 ft
  have i2 := H2.inside (c := (a2, kn)) (by simp)
  have b := H.bounds; have th := H.thread; have ro := H.room; have sl := size_lt kn2
  simp only at i2
  have on : (wd m (wd m p) * s + 8).toNat ≤ size kn := by
    rw [cp.1]
    simp only [BitVec.ult, decide_eq_true_eq] at lt
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt lt) (Nat.le_max_left _ 1))) 8) rn
  refine (wd_congr fun x hx => ?_).trans H2.found
  have x1 : t.toNat + 8 ≤ x.toNat ∧ x.toNat < t.toNat + 16 := by bv_omega
  rw [st8_far hp.1 fun h => ?_]
  · exact copy_out _ _ _ _ _ (by bv_omega)
  · rcases hp.2 x h.1 h.2 with ⟨c, hc, h1, h2⟩ | h'
    · have := H.inside (c := c) (by simp [hc]); omega
    · exact h' (.inr (.inr x1))

/-- What a piece leaves behind. -/
theorem hold {again : Bool} {o : Cells} {a b c r : W} (H : Heap t R m lo hi free used) (A : Asked t R lo hi used m a b c o) (e : effect again t m a b c o = some (r, m')) (U : Moved m m' r a b c used used' o) :
    (∃ free', Heap t R m' lo hi free' used') ∧
      ∀ x : W, ¬ (lo ≤ x.toNat ∧ x.toNat < hi) → ¬ (R.toNat + 128 ≤ x.toNat ∧ x.toNat < R.toNat + 864) → (o = .grow → ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8)) → m' x = m x := by
  have bo := H.bounds; have ro := H.room
  have giving : ∀ {k : Nat} {rest : List Cell}, used.Perm ((a, k) :: rest) → m' = give t m a (headAt k) → (∃ free', Heap t R m' lo hi free' rest) ∧
      ∀ x : W, ¬ (lo ≤ x.toNat ∧ x.toNat < hi) → ¬ (R.toNat + 128 ≤ x.toNat ∧ x.toNat < R.toNat + 864) → m' x = m x := fun {k rest} p e => by
    subst e
    have H1 := H.perm p
    have c1 := H1.cell (a, k) (by simp); have i1 := H1.inside (c := (a, k)) (by simp)
    have := size_ge c1.1
    simp only at c1 i1 this
    refine ⟨(give_back H1).1, fun x h1 h2 => give_far H.found ro.1 (by simp only [BitVec.toNat_ofNat]; omega) (by omega) (by omega) h2⟩
  -- a cell in use is of one size
  have one : ∀ {a : W} {j k : Nat} {rest : List Cell}, (a, j) ∈ used → used.Perm ((a, k) :: rest) → j = k := fun {a j k rest} h p => by
    have H1 := H.perm p
    rcases List.mem_cons.1 (p.mem_iff.1 h) with h | h
    · exact congrArg Prod.snd h
    · have q := H1.pair
      rw [List.cons_append, List.pairwise_cons] at q
      have q := q.1 _ (List.mem_append_left _ h)
      have s1 := size_ge (H1.cell (a, k) (by simp)).1; have s2 := size_ge (H1.cell (a, j) (by simp [h])).1
      unfold Apart at q; simp only at q s1 s2; omega
  cases o with
  | take =>
    obtain ⟨k, k1, k2, rfl, rfl⟩ := A
    obtain ⟨k', k3, hk, rfl⟩ := U
    obtain rfl := head_inj k2 k3 hk
    exact ⟨(take_new H k1 k2 e).1, fun x _ h _ => take_far H k2 e h⟩
  | give =>
    obtain ⟨k, hk, rfl⟩ := A
    obtain ⟨k', p⟩ := U
    obtain rfl := one hk p
    simp only [effect, Option.some.injEq, Prod.mk.injEq] at e
    have g := giving p e.2.symm
    exact ⟨g.1, fun x h1 h2 _ => g.2 x h1 h2⟩
  | new =>
    obtain ⟨k, k3, ⟨x, f, l⟩, rfl⟩ := U
    simp only [effect, newArr, f, Option.bind_some] at e
    obtain ⟨k', k1, k2, c1, l1, _⟩ := fit_size (c := x.1) (l := x.2) A (by rw [f])
    obtain rfl := head_inj k2 k3 (l1.symm.trans l)
    rw [c1, l1] at e
    exact ⟨(take_new H k1 k2 e).1, fun x _ h _ => take_far H k2 e h⟩
  | fill =>
    obtain ⟨k, hk, h1, h2, h3⟩ := A
    cases U
    simp only [effect, Option.some.injEq, Prod.mk.injEq] at e
    have c1 := H.cell (a, k) (by simp [hk]); have i1 := H.inside (c := (a, k)) (by simp [hk]); have sl := size_lt c1.2.1
    simp only at c1 i1 sl
    have F : ∀ x : W, ¬ Cell.has (a, k) x → m' x = m x := fun x hx => by
      rw [← e.2]
      refine (fill_copies rfl h1 h2 (by omega)).2 x fun h => hx ?_
      unfold Cell.has; simp only
      generalize (wd m a).toNat * c.toNat = N at *
      bv_omega
    exact ⟨⟨free, H.write fun x hx _ => F x (hx _ hk)⟩, fun x h _ _ => F x fun hx => h (by unfold Cell.has at hx; simp only at hx; omega)⟩
  | free =>
    obtain ⟨_, k, hk, x, f, l⟩ := A
    obtain ⟨k', p⟩ := U
    obtain rfl := one hk p
    simp only [effect, freeArr, f, Option.map_some, Option.some.injEq, Prod.mk.injEq, l] at e
    have g := giving p e.2.symm
    exact ⟨g.1, fun x h1 h2 _ => g.2 x h1 h2⟩
  | grow =>
    obtain ⟨hs, k, rest, p, hp, hk⟩ := A
    obtain ⟨j, k', rest', p', rfl, k3, hu⟩ := U
    obtain rfl := one (p.mem_iff.2 (.head _)) p'
    have p2 : rest'.Perm rest := (List.perm_cons _).1 (p'.symm.trans p)
    have hp' : Place t R lo hi rest' a := ⟨hp.1, fun x h1 h2 => (hp.2 x h1 h2).imp (fun ⟨c, h, h'⟩ => ⟨c, p2.mem_iff.2 h, h'⟩) id⟩
    obtain ⟨j', free', G, _, _, g1, g2, g3⟩ := grow_array (H.perm p') hs hp' hk e
    have : j' = k' := by
      split at g1
      · rename_i lt
        rw [ite_eq_left lt] at hu
        obtain ⟨x, f, l⟩ := hu; obtain ⟨x', f', l'⟩ := g1
        obtain rfl := Option.some.inj (f.symm.trans f')
        exact head_inj g2 k3 (l'.symm.trans l)
      · rename_i lt
        rw [ite_eq_right lt] at hu
        rw [g1, hu]
    subst this
    exact ⟨⟨free', G⟩, fun x h1 h2 h3 => g3 x h1 h2 (h3 rfl)⟩
end

end Ki.Vec
