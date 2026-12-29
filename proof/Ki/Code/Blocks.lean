import Ki.Code.Lanes
/-! What the loops of `dot` over blocks have in common: the way from block to block, and sums of 32 products. -/
namespace Ki.Vec

/-- The registers that go on from block to block, and by how much. -/
abbrev Moves := List (Nat × W)

/-- What the body of a loop does with one block: the count in register n goes down, the pointers go on, val is added to register v; K is kept. -/
def Body (c : Code) (E : Env) (body exit n v : Nat) (mv : Moves) (lst : List Nat) (K : State → Prop) (val : (W → BitVec 8) → (Nat → W) → BitVec 32) : Prop :=
  ∀ s, s.pc = body → K s → ∃ t, Go c s t ∧ t.pc = (if s.r n - 1 = 0 then exit else body) ∧ t.r n = s.r n - 1 ∧ (∀ p ∈ mv, t.r p.1 = s.r p.1 + p.2) ∧ Same lst s t ∧ K t ∧
    lane 32 (t.v v) 0 = E.add32 (lane 32 (s.v v) 0) (val s.mem s.r)

structure Outer (E : Env) (body exit n v : Nat) (mv : Moves) (lst : List Nat) (K : State → Prop) (val : (W → BitVec 8) → (Nat → W) → BitVec 32) (z : BitVec 32) (s : State) (k : Nat) (u : State) : Prop where
  pc : u.pc = if u.r n = 0 then exit else body
  cnt : u.r n = BitVec.ofNat 64 ((s.r n).toNat - k)
  ptr : ∀ p ∈ mv, u.r p.1 = s.r p.1 + BitVec.ofNat 64 k * p.2
  same : Same lst s u
  keep : K u
  acc : lane 32 (u.v v) 0 = blocks E.add32 z (fun k => val s.mem fun q => s.r q + BitVec.ofNat 64 k * ((mv.lookup q).getD 0)) k

/-- All the blocks. -/
theorem outer {c : Code} {E : Env} {body exit n v : Nat} {mv : Moves} {lst : List Nat} {K : State → Prop} {val : (W → BitVec 8) → (Nat → W) → BitVec 32} (h : Body c E body exit n v mv lst K val)
    (hv : ∀ m r r', (∀ p ∈ mv, r p.1 = r' p.1) → val m r = val m r') (hmv : ∀ p ∈ mv, mv.lookup p.1 = some p.2) (s : State) (hp : s.pc = if s.r n = 0 then exit else body) (hK : K s) :
    ∃ t, Go c s t ∧ t.pc = exit ∧ Same lst s t ∧
      lane 32 (t.v v) 0 = blocks E.add32 (lane 32 (s.v v) 0) (fun k => val s.mem fun q => s.r q + BitVec.ofNat 64 k * ((mv.lookup q).getD 0)) (s.r n).toNat := by
  have hn := (s.r n).isLt
  obtain ⟨t, g, ht⟩ := loop (Outer E body exit n v mv lst K val (lane 32 (s.v v) 0) s) (s.r n).toNat (by
    intro i u hi hu
    have hne : u.r n ≠ 0 := by
      rw [hu.cnt]; intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      have z : (0 : W).toNat = 0 := rfl
      omega
    obtain ⟨t, g, p1, p2, p3, p4, p5, p6⟩ := h u (by rw [hu.pc, ite_eq_right hne]) hu.keep
    refine ⟨t, g, by rw [p1, p2], ?_, fun p hp => ?_, hu.same.trans p4, p5, ?_⟩
    · rw [p2, hu.cnt]; bv_omega
    · rw [p3 p hp, hu.ptr p hp, BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_mul]
      congr 2
      simp
    · rw [p6, hu.acc, hu.same.mem]
      simp only [blocks]
      congr 1
      exact hv _ _ _ fun p hp => by rw [hu.ptr p hp, hmv p hp]; rfl) (s.r n).toNat (Nat.le_refl _) s
    ⟨hp, by simp, fun p _ => by simp, Same.refl _ _, hK, rfl⟩
  refine ⟨t, g, ?_, ht.same, ht.acc⟩
  rw [ht.pc, ht.cnt]; simp

/-! Sums of 32 products. -/

theorem isum_congr {f g : Nat → BitVec 32} : ∀ {n}, (∀ i < n, f i = g i) → isum f n = isum g n
  | 0, _ => rfl
  | n + 1, h => by rw [isum, isum, isum_congr fun i hi => h i (by omega), h n (by omega)]
/-- Lane j of four or eight, as the loops fill them. -/
def quad (f : Nat → BitVec 32) (j : Nat) : BitVec 32 := f (2 * j) + f (2 * j + 1)
theorem sum32 (f : Nat → BitVec 32) (l : Nat → BitVec 32) (h : ∀ k < 4, l k = quad f k + quad f (4 + k) + quad f (8 + k) + quad f (12 + k)) : l 0 + l 1 + l 2 + l 3 = isum f 32 := by
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  simp only [quad, isum, Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.zero_add]
  rw [show (0 : BitVec 32) + f 0 = f 0 from BitVec.zero_add _]
  ac_rfl
theorem halves (f : Nat → BitVec 32) : isum (fun t => f t + f (t + 16)) 16 = isum f 32 := by
  simp only [isum, Nat.reduceAdd]
  rw [show (0 : BitVec 32) + (f 0 + f (0 + 16)) = f 0 + f 16 from BitVec.zero_add _, show (0 : BitVec 32) + f 0 = f 0 from BitVec.zero_add _]
  ac_rfl

/-! Halves of bytes. -/

theorem nib_low : ∀ b : BitVec 8, ((b &&& 15#8) - 8).signExtend 32 = (b &&& 15#8).setWidth 32 - 8 := by decide +kernel
theorem nib_high : ∀ b : BitVec 8, ((b >>> 4) - 8).signExtend 32 = (b >>> 4).setWidth 32 - 8 := by decide +kernel
theorem nib_low0 : ∀ b : BitVec 8, ((b &&& 15#8) - 0).signExtend 32 = (b &&& 15#8).setWidth 32 - 0 := by decide +kernel
theorem nib_high0 : ∀ b : BitVec 8, ((b >>> 4) - 0).signExtend 32 = (b >>> 4).setWidth 32 - 0 := by decide +kernel
theorem le15_low : ∀ b : BitVec 8, (b &&& 15#8).toNat ≤ 15 := by decide +kernel
theorem le15_high : ∀ b : BitVec 8, (b >>> 4).toNat ≤ 15 := by decide +kernel

theorem lane_8_16 {n : Nat} (f : Nat → BitVec 16) {i : Nat} (h : i < 2 * n) (hn : n ≤ 16) : lane 8 (mk 16 n f) i = (f (i / 2)).extractLsb' (8 * (i % 2)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : i * 8 + j < n * 16 := by omega
  have h2 : (i * 8 + j) / 16 = i / 2 := by omega
  have h3 : (i * 8 + j) % 16 = 8 * (i % 2) + j := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [getLsbD_mk 16 (by decide) f n, h2, h3]
  have h4 : i * 8 + j < 256 := by omega
  have h5 : 8 * (i % 2) + j < 16 := by omega
  simp [h1, h4]
/-- The upper halves: a shift of 16 bits, then a mask of bytes. -/
theorem shifted (x : BitVec 256) {n i : Nat} (h : i < 2 * n) (hn : n ≤ 16) : lane 8 (mk 16 n fun i => lane 16 x i >>> 4) i &&& 15#8 = lane 8 x i >>> 4 := by
  rw [lane_8_16 _ h hn]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e : (15#8).getLsbD j = decide (j < 4) := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, lane, hj, decide_true, Bool.true_and, e]
  by_cases h4 : j < 4
  · have h1 : 4 + (8 * (i % 2) + j) < 16 := by omega
    have h2 : i / 2 * 16 + (4 + (8 * (i % 2) + j)) = i * 8 + (4 + j) := by omega
    have h3 : 4 + j < 8 := by omega
    simp only [h4, h1, h2, h3, decide_true, Bool.true_and, Bool.and_true]
  · have h3 : ¬ 4 + j < 8 := by omega
    simp only [h4, h3, decide_false, Bool.and_false, Bool.false_and]

theorem lane_8_32 {n : Nat} (c : BitVec 32) (b : BitVec 8) (hc : c = b ++ b ++ b ++ b) {i : Nat} (h : i < 4 * n) (hn : n ≤ 8) : lane 8 (mk 32 n fun _ => c) i = b := by
  subst hc
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : i * 8 + j < n * 32 := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [getLsbD_mk 32 (by decide) _ n]
  have h0 : i * 8 + j < 256 := by omega
  have : (i * 8 + j) % 32 = j ∨ (i * 8 + j) % 32 = 8 + j ∨ (i * 8 + j) % 32 = 16 + j ∨ (i * 8 + j) % 32 = 24 + j := by omega
  rcases this with e | e | e | e <;> simp only [h1, h0, e, decide_true, Bool.true_and, BitVec.getLsbD_append]
  · simp [hj]
  · have : ¬ 8 + j < 8 := by omega
    simp [this, hj]
  · have h1 : ¬ 16 + j < 8 := by omega
    have h2 : ¬ 16 + j - 8 < 8 := by omega
    have h3 : 16 + j - 8 - 8 = j := by omega
    simp [h1, h2, h3, hj]
  · have h1 : ¬ 24 + j < 8 := by omega
    have h2 : ¬ 24 + j - 8 < 8 := by omega
    have h4 : ¬ 24 + j - 8 - 8 < 8 := by omega
    have h3 : 24 + j - 8 - 8 - 8 = j := by omega
    simp [h1, h2, h3, h4, hj]

/-! Products as `vpmaddubsw` has them: nothing is cut off. -/

theorem ofInt_sub {w : Nat} (x y : Int) : BitVec.ofInt w (x - y) = BitVec.ofInt w x - BitVec.ofInt w y := by
  have h : BitVec.ofInt w (x - y) + BitVec.ofInt w y = BitVec.ofInt w x := by rw [← BitVec.ofInt_add]; congr 1; omega
  rw [← h, BitVec.add_sub_cancel]
theorem sext_ofInt (z : Int) (h1 : -32768 ≤ z) (h2 : z ≤ 32767) : (BitVec.ofInt 16 z).signExtend 32 = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
theorem sext_int (y : BitVec 8) : y.signExtend 32 = BitVec.ofInt 32 y.toInt := by
  rw [← BitVec.toInt_signExtend_of_le (show 8 ≤ 32 by decide), BitVec.ofInt_toInt]
theorem zext_int (u : BitVec 8) : u.setWidth 32 = BitVec.ofInt 32 u.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := u.isLt
  simp [BitVec.toNat_ofInt]
theorem small (u y : BitVec 8) (h : u.toNat ≤ 15) : -1920 ≤ (u.toNat : Int) * y.toInt ∧ (u.toNat : Int) * y.toInt ≤ 1920 := by
  have h1 := y.toInt_lt; have h2 := y.le_toInt
  have : ((u.toNat : Int) * y.toInt).natAbs ≤ 15 * 128 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  omega
/-- Two products less z times the same: as the loop over halves of bytes has them. -/
theorem pair (u u' z y y' : BitVec 8) (h : u.toNat ≤ 15) (h' : u'.toNat ≤ 15) (hz : z.toNat ≤ 15) :
    (BitVec.ofInt 16 (max (-32768) (min 32767 ((u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt))) - BitVec.ofInt 16 (max (-32768) (min 32767 ((z.toNat : Int) * y.toInt + (z.toNat : Int) * y'.toInt)))).signExtend 32 =
      (u.setWidth 32 - z.setWidth 32) * y.signExtend 32 + (u'.setWidth 32 - z.setWidth 32) * y'.signExtend 32 := by
  have a1 := small u y h; have a2 := small u' y' h'; have a3 := small z y hz; have a4 := small z y' hz
  have e1 : max (-32768) (min 32767 ((u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt)) = (u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt := by omega
  have e2 : max (-32768) (min 32767 ((z.toNat : Int) * y.toInt + (z.toNat : Int) * y'.toInt)) = (z.toNat : Int) * y.toInt + (z.toNat : Int) * y'.toInt := by omega
  rw [e1, e2, ← ofInt_sub, sext_ofInt _ (by omega) (by omega), zext_int, zext_int, zext_int, sext_int, sext_int, ← ofInt_sub, ← ofInt_sub, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  congr 1
  rw [Int.sub_mul, Int.sub_mul]
  omega
theorem pair1 (u u' y y' : BitVec 8) (h : u.toNat ≤ 15) (h' : u'.toNat ≤ 15) :
    (BitVec.ofInt 16 (max (-32768) (min 32767 ((u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt)))).signExtend 32 =
      u.setWidth 32 * y.signExtend 32 + u'.setWidth 32 * y'.signExtend 32 := by
  have a1 := small u y h; have a2 := small u' y' h'
  have e1 : max (-32768) (min 32767 ((u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt)) = (u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt := by omega
  rw [e1, sext_ofInt _ (by omega) (by omega), zext_int, zext_int, sext_int, sext_int, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]

/-! When two memories give the same sum. -/

theorem blocks_congr {α} {add : α → α → α} {z : α} {g g' : Nat → α} : ∀ {n}, (∀ k < n, g k = g' k) → blocks add z g n = blocks add z g' n
  | 0, _ => rfl
  | n + 1, h => by rw [blocks, blocks, blocks_congr fun k hk => h k (by omega), h n (by omega)]
theorem dotq_congr (E : Env) (mulr w size) (m m' : W → BitVec 8) (a b sa sb : W) : ∀ n, (∀ k < n, bsum w m' (a + BitVec.ofNat 64 k * size) (b + BitVec.ofNat 64 k * 32) = bsum w m (a + BitVec.ofNat 64 k * size) (b + BitVec.ofNat 64 k * 32)) →
    (∀ k < n, ld m' (sa + BitVec.ofNat 64 k * 4) 4 = ld m (sa + BitVec.ofNat 64 k * 4) 4) → (∀ k < n, ld m' (sb + BitVec.ofNat 64 k * 4) 4 = ld m (sb + BitVec.ofNat 64 k * 4) 4) →
    dotq E mulr w size m' a b sa sb n = dotq E mulr w size m a b sa sb n := fun n h1 h2 h3 => blocks_congr fun k hk => by
  show mulr (E.mul32 (ld m' _ 4) (ld m' _ 4)) (E.itof (bsum w m' _ _)) = _
  rw [h1 k hk, h2 k hk, h3 k hk]
theorem bsum_congr {w : (W → BitVec 8) → W → Nat → BitVec 32} {m m' : W → BitVec 8} {p q : W} (h : ∀ t < 32, w m' p t = w m p t) (h' : ∀ t < 32, m' (q + BitVec.ofNat 64 t) = m (q + BitVec.ofNat 64 t)) :
    bsum w m' p q = bsum w m p q := isum_congr fun t ht => by simp only [h t ht, w8, h' t ht]

theorem cmp_v (s : State) (n : Nat) (a b : W) : (s.cmp n a b).v = s.v := rfl
theorem cmp_mem (s : State) (n : Nat) (a b : W) : (s.cmp n a b).mem = s.mem := rfl
theorem jump_v (s : State) (n t : Nat) (c : W → W → Bool) : (s.jump n t c).v = s.v := by unfold State.jump; split <;> rfl
theorem jump_mem (s : State) (n t : Nat) (c : W → W → Bool) : (s.jump n t c).mem = s.mem := by unfold State.jump; split <;> rfl
theorem dec_v (s : State) (n d : Nat) : (s.dec n d).v = s.v := rfl
theorem dec_mem (s : State) (n d : Nat) : (s.dec n d).mem = s.mem := rfl
theorem dec_same (s : State) (n d : Nat) : (s.dec n d).r d = s.r d - 1 := by simp [State.dec, State.keep, State.cmp, put]
theorem dec_r (s : State) (n d : Nat) {q : Nat} (h : q ≠ d) : (s.dec n d).r q = s.r q := by simp [State.dec, State.keep, State.cmp, put, h]

theorem one_mul16 (x : BitVec 16) : x.signExtend 32 * (1#16).signExtend 32 = x.signExtend 32 := by
  rw [show (1#16).signExtend 32 = 1#32 from rfl, BitVec.mul_one]
theorem pick0 (i : Nat) (h : i < 4) : pick [0, 0, 0, 0] i = 0 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl
theorem nib_low' : ∀ b : BitVec 8, ((b &&& 15#8) - 8#8).signExtend 32 = (b &&& 15#8).setWidth 32 - 8 := by decide +kernel
theorem nib_high' : ∀ b : BitVec 8, ((b >>> 4) - 8#8).signExtend 32 = (b >>> 4).setWidth 32 - 8 := by decide +kernel
theorem lane_16_32 {n : Nat} (c : BitVec 32) (b : BitVec 16) (hc : c = b ++ b) {i : Nat} (h : i < 2 * n) (hn : n ≤ 8) : lane 16 (mk 32 n fun _ => c) i = b := by
  subst hc
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : i * 16 + j < n * 32 := by omega
  have h0 : i * 16 + j < 256 := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [getLsbD_mk 32 (by decide) _ n]
  have : (i * 16 + j) % 32 = j ∨ (i * 16 + j) % 32 = 16 + j := by omega
  rcases this with e | e <;> simp only [h1, h0, e, decide_true, Bool.true_and, BitVec.getLsbD_append]
  · simp [hj]
  · have : ¬ 16 + j < 16 := by omega
    simp [this, hj]
/-- If the lanes of 32 bits are all b, b, b, b, those of 8 are b. -/
theorem low_const {n : Nat} (x : BitVec 256) (b : BitVec 8) (h : ∀ k < n, lane 32 x k = b ++ b ++ b ++ b) {i : Nat} (hi : i < 4 * n) : lane 8 x i = b := by
  have e := lane_8_32 (n := 1) _ b (h (i / 4) (by omega)) (i := i % 4) (by omega) (by omega)
  rw [← e]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : i % 4 * 8 + j < 32 := by omega
  have h0 : i % 4 * 8 + j < 256 := by omega
  have h2 : i / 4 * 32 + (i % 4 * 8 + j) = i * 8 + j := by omega
  have h3 : (i % 4 * 8 + j) / 32 = 0 := by omega
  have h4 : (i % 4 * 8 + j) % 32 = i % 4 * 8 + j := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [getLsbD_mk 32 (by decide) _ 1, h4]
  simp only [BitVec.getLsbD_extractLsb', h1, h0, h2, decide_true, Bool.true_and, Nat.one_mul]
theorem sum8 (f : Nat → BitVec 32) : (quad f 0 + quad f (8 + 0) + (quad f (0 + 4) + quad f (8 + (0 + 4)))) + (quad f 1 + quad f (8 + 1) + (quad f (1 + 4) + quad f (8 + (1 + 4)))) +
    (quad f 2 + quad f (8 + 2) + (quad f (2 + 4) + quad f (8 + (2 + 4)))) + (quad f 3 + quad f (8 + 3) + (quad f (3 + 4) + quad f (8 + (3 + 4)))) = isum f 32 := by
  rw [← sum32 f (fun k => quad f k + quad f (4 + k) + quad f (8 + k) + quad f (12 + k)) fun _ _ => rfl]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  ac_rfl
theorem sum16 (f : Nat → BitVec 32) : (quad f (2 * 0) + quad f (2 * 0 + 1) + (quad f (2 * (0 + 4)) + quad f (2 * (0 + 4) + 1))) + (quad f (2 * 1) + quad f (2 * 1 + 1) + (quad f (2 * (1 + 4)) + quad f (2 * (1 + 4) + 1))) +
    (quad f (2 * 2) + quad f (2 * 2 + 1) + (quad f (2 * (2 + 4)) + quad f (2 * (2 + 4) + 1))) + (quad f (2 * 3) + quad f (2 * 3 + 1) + (quad f (2 * (3 + 4)) + quad f (2 * (3 + 4) + 1))) = isum f 32 := by
  rw [← sum32 f (fun k => quad f k + quad f (4 + k) + quad f (8 + k) + quad f (12 + k)) fun _ _ => rfl]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  ac_rfl

/-- Up by 32 bits and down again: the upper half is gone. -/
theorem up_down (x : BitVec 32) : (x.signExtend 64 * (4294967296 : BitVec 64)) >>> 32 = wide x := by
  have e : x.signExtend 64 * (4294967296 : BitVec 64) = x.signExtend 64 <<< 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rfl
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [wide, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  by_cases h : i < 32
  · have h1 : 32 + i < 64 := by omega
    have h2 : ¬ 32 + i < 32 := by omega
    have h3 : 32 + i - 32 = i := by omega
    simp [h, h1, h2, h3, hi]
  · have h1 : ¬ 32 + i < 64 := by omega
    simp [h, h1, hi, BitVec.getLsbD_of_ge x i (by omega)]
theorem lowb (b : BitVec 8) : ((b.signExtend 64).setWidth 32 : BitVec 32) = b.signExtend 32 := low_sext (by omega) b
theorem nibl64 : ∀ b : BitVec 8, ((b.setWidth 64 &&& 0xf) + 0xfffffffffffffff8).setWidth 32 = (b &&& 15#8).setWidth 32 - (8 : BitVec 32) := by decide +kernel
theorem nibh64 : ∀ b : BitVec 8, ((b.setWidth 64 >>> 4) + 0xfffffffffffffff8).setWidth 32 = (b >>> 4).setWidth 32 - (8 : BitVec 32) := by decide +kernel
/-- The first n numbers of a sum over halves of bytes, byte by byte. -/
def both (f : Nat → BitVec 32) : Nat → BitVec 32 := isum fun t => f t + f (t + 16)

end Ki.Vec
