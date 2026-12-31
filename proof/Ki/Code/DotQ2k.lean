import Ki.Code.DotQ2kTab
/-! The loop of `dot` over blocks of Q2_K on x86-64: a part of 32 numbers, the way from part to part, both ways from the beginning to the end (`dot_q2k_x86`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace Ki.Vec

/-- What a way through the loop does with part j of a block: `D` is what it holds of the block, `K` what it keeps all the time. -/
def Part (c : Code) (E : Env) (V : (W → BitVec 8) → W → W → W → Nat → BitVec 32) (Z : W) (bd ex : Nat) (lst : List Nat) (K : State → Prop) (D : (W → BitVec 8) → W → State → Prop) : Prop :=
  ∀ s j, j < 8 → s.pc = bd → s.r 2 = BitVec.ofNat 64 j → K s → D s.mem (s.r 7) s → ∃ t, Go c s t ∧ Same lst s t ∧ K t ∧ t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4 ∧
    lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (V s.mem (s.r 7) (s.r 12) (s.r 10) j) ∧
    (j + 1 < 8 → t.pc = bd ∧ t.r 2 = BitVec.ofNat 64 (j + 1) ∧ t.r 7 = s.r 7 ∧ t.r 6 = s.r 6 ∧ D t.mem (t.r 7) t) ∧
    (j + 1 = 8 → t.r 6 = s.r 6 - 1 ∧ (s.r 6 - 1 = 0 → t.pc = ex) ∧ (s.r 6 - 1 ≠ 0 → t.pc = bd ∧ t.r 2 = 0 ∧ t.r 7 = s.r 7 + Z ∧ D t.mem (t.r 7) t))

structure Parts (E : Env) (V : (W → BitVec 8) → W → W → W → Nat → BitVec 32) (Z : W) (bd ex : Nat) (lst : List Nat) (K : State → Prop) (D : (W → BitVec 8) → W → State → Prop) (s : State) (k : Nat) (u : State) : Prop where
  same : Same lst s u
  keep : K u
  p12 : u.r 12 = s.r 12 + BitVec.ofNat 64 k * 32
  p10 : u.r 10 = s.r 10 + BitVec.ofNat 64 k * 4
  acc : lane 32 (u.v 7) 0 = blocks E.add32 (lane 32 (s.v 7) 0)
    (fun k => V s.mem (s.r 7 + BitVec.ofNat 64 (k / 8) * Z) (s.r 12 + BitVec.ofNat 64 k * 32) (s.r 10 + BitVec.ofNat 64 k * 4) (k % 8)) k
  cnt : u.r 6 = BitVec.ofNat 64 ((s.r 6).toNat - k / 8)
  more : k < 8 * (s.r 6).toNat → u.pc = bd ∧ u.r 2 = BitVec.ofNat 64 (k % 8) ∧ u.r 7 = s.r 7 + BitVec.ofNat 64 (k / 8) * Z ∧ D u.mem (u.r 7) u
  last : k = 8 * (s.r 6).toNat → u.pc = ex

theorem next (x : W) (k : Nat) (y : W) : x + BitVec.ofNat 64 k * y + y = x + BitVec.ofNat 64 (k + 1) * y := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_mul]
  congr 2
  simp

/-- All the parts of all the blocks. -/
theorem parts {c : Code} {E : Env} {V : (W → BitVec 8) → W → W → W → Nat → BitVec 32} {Z : W} {bd ex : Nat} {lst : List Nat} {K : State → Prop} {D : (W → BitVec 8) → W → State → Prop} (h : Part c E V Z bd ex lst K D)
    (s : State) (hp : s.pc = bd) (h2 : s.r 2 = 0) (h6 : s.r 6 ≠ 0) (hK : K s) (hD : D s.mem (s.r 7) s) :
    ∃ t, Go c s t ∧ t.pc = ex ∧ Same lst s t ∧ lane 32 (t.v 7) 0 = blocks E.add32 (lane 32 (s.v 7) 0)
      (fun k => V s.mem (s.r 7 + BitVec.ofNat 64 (k / 8) * Z) (s.r 12 + BitVec.ofNat 64 k * 32) (s.r 10 + BitVec.ofNat 64 k * 4) (k % 8)) (8 * (s.r 6).toNat) := by
  have hn := (s.r 6).isLt
  have pos : 0 < (s.r 6).toNat := by
    rcases Nat.eq_zero_or_pos (s.r 6).toNat with e | e
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [e]; rfl)) h6
    · exact e
  obtain ⟨t, g, ht⟩ := loop (Parts E V Z bd ex lst K D s) (8 * (s.r 6).toNat) (by
    intro k u hk hu
    obtain ⟨a1, a2, a3, a4⟩ := hu.more hk
    obtain ⟨t, g, b1, b2, b3, b4, b5, b6, b7⟩ := h u (k % 8) (Nat.mod_lt _ (by decide)) a1 a2 hu.keep a4
    have acc : lane 32 (t.v 7) 0 = blocks E.add32 (lane 32 (s.v 7) 0) (fun k => V s.mem (s.r 7 + BitVec.ofNat 64 (k / 8) * Z) (s.r 12 + BitVec.ofNat 64 k * 32)
        (s.r 10 + BitVec.ofNat 64 k * 4) (k % 8)) (k + 1) := by
      rw [b5, hu.acc, hu.same.mem, a3, hu.p12, hu.p10]; rfl
    have p12 : t.r 12 = s.r 12 + BitVec.ofNat 64 (k + 1) * 32 := by rw [b3, hu.p12, next]
    have p10 : t.r 10 = s.r 10 + BitVec.ofNat 64 (k + 1) * 4 := by rw [b4, hu.p10, next]
    by_cases hj : k % 8 + 1 < 8
    · obtain ⟨c1, c2, c3, c4, c5⟩ := b6 hj
      have e1 : (k + 1) / 8 = k / 8 := by omega
      have e2 : (k + 1) % 8 = k % 8 + 1 := by omega
      exact ⟨t, g, hu.same.trans b1, b2, p12, p10, acc, by rw [c4, hu.cnt, e1], fun _ => ⟨c1, by rw [c2, e2], by rw [c3, a3, e1], c5⟩, fun e => by omega⟩
    · obtain ⟨c1, c2, c3⟩ := b7 (by omega)
      have e1 : (k + 1) / 8 = k / 8 + 1 := by omega
      have e2 : (k + 1) % 8 = 0 := by omega
      have e3 : u.r 6 - 1 = BitVec.ofNat 64 ((s.r 6).toNat - (k / 8 + 1)) := by rw [hu.cnt]; bv_omega
      refine ⟨t, g, hu.same.trans b1, b2, p12, p10, acc, by rw [c1, e3, e1], fun hm => ?_, fun e => c2 ?_⟩
      · obtain ⟨d1, d2, d3, d4⟩ := c3 (by rw [e3]; intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; have z : (0 : W).toNat = 0 := rfl; omega)
        exact ⟨d1, by rw [d2, e2]; rfl, by rw [d3, a3, e1, next], d4⟩
      · rw [e3, show (s.r 6).toNat - (k / 8 + 1) = 0 by omega]; rfl) (8 * (s.r 6).toNat) (Nat.le_refl _) s
    ⟨Same.refl _ _, hK, by simp, by simp, rfl, by simp, fun _ => ⟨hp, by rw [h2]; rfl, by simp, hD⟩, fun e => by omega⟩
  exact ⟨t, g, ht.last rfl, ht.same, ht.acc⟩

/-! A part with AVX2: lanes. -/

theorem lane_64_32 (y : BitVec 32) : lane 64 (mk 32 1 fun _ => y) 0 = y.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_mk 32 (by decide) _ 1]
  by_cases h : i < 32
  · have h1 : 0 * 64 + i < 1 * 32 := by omega
    have h0 : 0 * 64 + i < 256 := by omega
    have h2 : (0 * 64 + i) % 32 = i := by omega
    simp only [h1, h0, h2, hi, decide_true, Bool.true_and, BitVec.getLsbD_setWidth]
  · have h1 : ¬ 0 * 64 + i < 1 * 32 := by omega
    simp only [h1, hi, decide_false, decide_true, Bool.false_and, Bool.true_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge y i (by omega)]
theorem lane_16_64 {n : Nat} (f : Nat → BitVec 64) (i j : Nat) (hi : i < n) (hj : j < 4) (hn : n ≤ 4) : lane 16 (mk 64 n f) (4 * i + j) = (f i).extractLsb' (16 * j) 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have h1 : (4 * i + j) * 16 + b < n * 64 := by omega
  have h0 : (4 * i + j) * 16 + b < 256 := by omega
  have h2 : ((4 * i + j) * 16 + b) / 64 = i := by omega
  have h3 : ((4 * i + j) * 16 + b) % 64 = 16 * j + b := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [getLsbD_mk 64 (by decide) _ n, h2, h3]
  simp only [h1, h0, decide_true, Bool.true_and]
theorem and_lanes (x y : BitVec 256) {k : Nat} (hk : k < 16) : lane 16 (mk 8 32 fun i => lane 8 x i &&& lane 8 y i) k = lane 16 x k &&& lane 16 y k := by
  rw [lane_16_8 _ (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_and, lane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  by_cases h : j < 8
  · have e : 2 * k * 8 + j = k * 16 + j := by omega
    simp [h, e]
  · have e : (2 * k + 1) * 8 + (j - 8) = k * 16 + j := by omega
    have h8 : j - 8 < 8 := by omega
    simp [h, e, h8]
theorem down (x : BitVec 256) (K : Nat) (hK : K ≤ 6) {i : Nat} (hi : i < 32) : lane 8 (mk 16 16 fun j => lane 16 x j >>> K) i &&& 3#8 = (lane 8 x i >>> K) &&& 3#8 := by
  rw [lane_8_16 (n := 16) _ hi (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e : (3#8).getLsbD j = decide (j < 2) := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, lane, hj, decide_true, Bool.true_and, e]
  by_cases h4 : j < 2
  · have h1 : K + (8 * (i % 2) + j) < 16 := by omega
    have h2 : i / 2 * 16 + (K + (8 * (i % 2) + j)) = i * 8 + (K + j) := by omega
    have h3 : K + j < 8 := by omega
    simp only [h4, h1, h2, h3, decide_true, Bool.true_and, Bool.and_true]
  · simp only [h4, decide_false, Bool.and_false]
theorem words_lane (z : Nat → BitVec 8) {k : Nat} (hk : k < 16) : lane 16 (words z) k = (z (k / 8)).setWidth 16 := by
  have low16 : ∀ x : BitVec 8, (x.setWidth 64).extractLsb' (16 * 0) 16 = x.setWidth 16 := by decide +kernel
  have b : ∀ i < 4, lane 16 (mk 64 4 fun i => lane 64 (mk 64 2 fun i => (z i).setWidth 64) (pick [0, 0, 1, 1] i)) (4 * i + 0) = (z (i / 2)).setWidth 16 := fun i hi => by
    rw [lane_16_64 _ i 0 hi (by omega) (by omega)]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [pick] <;> rw [lane_mk (by decide) _ (by omega) (by omega), low16]
  unfold words
  simp only
  rw [lane_mk (by decide) _ hk (by omega)]
  by_cases h : k % 8 < 4
  · rw [ite_eq_left h, lane_mk (by decide) _ hk (by omega), ite_eq_left h, show k / 8 * 8 = 4 * (2 * (k / 8)) + 0 by omega, b _ (by omega)]
    congr 2; omega
  · have h' : ¬ (k / 8 * 8 + 4) % 8 < 4 := by omega
    rw [ite_eq_right h, lane_mk (by decide) _ (by omega) (by omega), ite_eq_right h', show k / 8 * 8 + 4 = 4 * (2 * (k / 8) + 1) + 0 by omega, b _ (by omega)]
    congr 2; omega

theorem scale16 : ∀ b : BitVec 8, (b.setWidth 16 &&& 15#16).signExtend 32 = (b &&& 15#8).setWidth 32 := by decide +kernel
theorem least16 : ∀ b : BitVec 8, (0#16 - b.setWidth 16 >>> 4).signExtend 32 = - (b >>> 4).setWidth 32 := by decide +kernel
theorem small31 (u y : BitVec 8) (h : u.toNat ≤ 31) : -3968 ≤ (u.toNat : Int) * y.toInt ∧ (u.toNat : Int) * y.toInt ≤ 3968 := by
  have h1 := y.toInt_lt; have h2 := y.le_toInt
  have : ((u.toNat : Int) * y.toInt).natAbs ≤ 31 * 128 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  omega
/-- Two products added in 16 bits: with weights below 32 nothing is cut off. -/
theorem pair31 (u u' y y' : BitVec 8) (h : u.toNat ≤ 31) (h' : u'.toNat ≤ 31) :
    (BitVec.ofInt 16 (max (-32768) (min 32767 ((u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt)))).signExtend 32 =
      u.setWidth 32 * y.signExtend 32 + u'.setWidth 32 * y'.signExtend 32 := by
  have a1 := small31 u y h; have a2 := small31 u' y' h'
  have e1 : max (-32768) (min 32767 ((u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt)) = (u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt := by omega
  rw [e1, sext_ofInt _ (by omega) (by omega), zext_int, zext_int, sext_int, sext_int, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
theorem le3 : ∀ b : BitVec 8, (b &&& 3#8).toNat ≤ 15 := by decide +kernel

/-- The eight lanes of `pmaddwd` over what `pmaddubsw` leaves: the sum of 32 products, each times what stands in the word of its pair. -/
theorem eight (x y z : BitVec 256) (u b : Nat → BitVec 32) (c : Nat → BitVec 32) (hx : ∀ i < 32, (lane 8 x i).toNat ≤ 31) (hu : ∀ i < 32, (lane 8 x i).setWidth 32 = u i)
    (hb : ∀ i < 32, (lane 8 y i).signExtend 32 = b i) (hz : ∀ k < 16, (lane 16 z k).signExtend 32 = c (k / 8)) :
    (lane 32 (madd 8 (maddub x y) z) 0 + lane 32 (madd 8 (maddub x y) z) 1) + (lane 32 (madd 8 (maddub x y) z) 2 + lane 32 (madd 8 (maddub x y) z) 3) +
      (lane 32 (madd 8 (maddub x y) z) 4 + lane 32 (madd 8 (maddub x y) z) 5) + (lane 32 (madd 8 (maddub x y) z) 6 + lane 32 (madd 8 (maddub x y) z) 7) = isum (fun t => c (t / 16) * (u t * b t)) 32 := by
  have w : ∀ k < 16, (lane 16 (maddub x y) k).signExtend 32 * (lane 16 z k).signExtend 32 = quad (fun t => c (t / 16) * (u t * b t)) k := fun k hk => by
    rw [maddub, lane_mk (by decide) _ hk (by omega), pair31 _ _ _ _ (hx _ (by omega)) (hx _ (by omega)), hz k hk, hu _ (by omega), hu _ (by omega), hb _ (by omega), hb _ (by omega)]
    simp only [quad]
    rw [show 2 * k / 16 = k / 8 by omega, show (2 * k + 1) / 16 = k / 8 by omega, BitVec.mul_comm, BitVec.mul_add]
  have m : ∀ j < 8, lane 32 (madd 8 (maddub x y) z) j = quad (fun t => c (t / 16) * (u t * b t)) (2 * j) + quad (fun t => c (t / 16) * (u t * b t)) (2 * j + 1) := fun j hj => by
    rw [madd, lane_mk (by decide) _ hj (by omega), w _ (by omega), w _ (by omega)]
  rw [m 0 (by omega), m 1 (by omega), m 2 (by omega), m 3 (by omega), m 4 (by omega), m 5 (by omega), m 6 (by omega), m 7 (by omega)]
  generalize (fun t => c (t / 16) * (u t * b t)) = f
  rw [← sum32 f (fun k => quad f k + quad f (4 + k) + quad f (8 + k) + quad f (12 + k)) fun _ _ => rfl]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  ac_rfl

/-! A part with AVX2. -/

def KA (s : State) : Prop := (∀ i < 32, lane 8 (s.v 8) i = 3#8) ∧ (∀ i < 32, lane 8 (s.v 9) i = 1#8) ∧ (∀ i < 16, lane 16 (s.v 10) i = 15#16) ∧ s.v 11 = 0
def DA (E : Env) (m : W → BitVec 8) (a : W) (s : State) : Prop := lane 32 (s.v 5) 0 = E.htof (ld m (a + 80) 2) ∧ lane 32 (s.v 6) 0 = E.htof (ld m (a + 82) 2)

theorem at4 : ∀ j < 8, wide (low (BitVec.ofNat 64 j) &&& 4) * 8 = BitVec.ofNat 64 (32 * (j / 4)) := by decide +kernel
theorem at3 : ∀ j < 8, (((low (BitVec.ofNat 64 j) &&& 3) + (low (BitVec.ofNat 64 j) &&& 3) : BitVec 32).setWidth 64).toNat = 2 * (j % 4) := by decide +kernel
theorem at1 : ∀ j < 8, wide (low (BitVec.ofNat 64 j) + 1) = BitVec.ofNat 64 (j + 1) := by decide +kernel
theorem at2 : ∀ j < 8, BitVec.ofNat 64 j * 2 = BitVec.ofNat 64 (2 * j) := by decide +kernel
theorem at8 : ∀ j < 8, (BitVec.ofNat 64 (j + 1) = 8#64) = (j + 1 = 8) := fun j hj => by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem ones8 : ∀ i < 32, (1#8).toNat ≤ 15 := fun _ _ => by decide

theorem part_avx (E : Env) : Part (qkx E) E (kval E E.htof fun x y => E.mul32 y x) 84 0xb6 0x162 [0, 2, 6, 7, 10, 12] KA (DA E) := by
  intro s j hj hp h2 hK hD
  obtain ⟨k8, k9, k10, k11⟩ := hK
  obtain ⟨d5, d6⟩ := hD
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := qkx_a1 E s hp
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := qkx_a2 E t1 p1
  obtain ⟨t3, g3, p3, r3, m3, v3, a3, b3⟩ := qkx_a3 E t2 p2
  obtain ⟨t4, g4, p4, r4, m4, v4, a4, b4⟩ := qkx_a4 E t3 p3
  obtain ⟨t5, g5, p5, r5, m5, v5, a5, b5⟩ := qkx_a5 E t4 p4
  obtain ⟨t6, g6, p6, r6, m6, v6, a6, b6⟩ := qkx_a6 E t5 p5
  obtain ⟨t7, g7, p7, r7, m7, v7, a7⟩ := qkx_a6b E t6 p6
  obtain ⟨t8, g8, p8, c8, r8, m8, v8⟩ := qkx_a7 E t7 p7
  have R2 : ∀ q, q ∉ [0] → t2.r q = s.r q := fun q hq => (r2 q hq).trans (r1 q hq)
  have R4 : ∀ q, q ∉ [0] → t4.r q = s.r q := fun q hq => by rw [r4, r3, R2 q hq]
  have R7 : ∀ q, q ∉ [0] → t7.r q = s.r q := fun q hq => by rw [r7, r6, r5, R4 q hq]
  have M2 := m2.trans m1; have M4 := (m4.trans m3).trans M2; have M7 := ((m7.trans m6).trans m5).trans M4
  have V2 : ∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t2.v q = s.v q := fun q hq => (v2 q hq).trans (v1 q hq)
  have V3 : ∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t3.v q = s.v q := fun q hq => (v3 q hq).trans (V2 q hq)
  have V6 : ∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t6.v q = s.v q := fun q hq => by rw [v6 q hq, v5 q hq, v4 q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)), V3 q hq]
  have V5 : ∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t5.v q = s.v q := fun q hq => by rw [v5 q hq, v4 q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)), V3 q hq]
  -- the 32 numbers
  have Q : ∀ i < 32, lane 8 (t2.v 0) i = (s.mem (s.r 7 + BitVec.ofNat 64 (16 + 32 * (j / 4) + i)) >>> (2 * (j % 4))) &&& 3#8 := fun i hi => by
    have e : s.r 7 + BitVec.ofNat 64 (32 * (j / 4)) + 16 + BitVec.ofNat 64 i = s.r 7 + BitVec.ofNat 64 (16 + 32 * (j / 4) + i) := by
      simp only [BitVec.ofNat_add]; rw [show (16 : W) = BitVec.ofNat 64 16 from rfl]; ac_rfl
    rw [a2 i hi, v1 8 (by decide), k8 i hi, r1 2 (by decide), h2, lane_64_32, at3 j hj, down _ _ (by omega) hi, a1 i hi, h2, at4 j hj, e]
  have Y : ∀ i < 32, (lane 8 (mk 8 32 fun i => t2.mem (t2.r 12 + BitVec.ofNat 64 i)) i).signExtend 32 = w8 s.mem (s.r 12) i := fun i hi => by
    rw [lane_mk (by decide) _ hi (by omega), M2, R2 12 (by decide)]; rfl
  have Z : ∀ i, t3.mem (t3.r 7 + t3.r 2 * 2 + BitVec.ofNat 64 i) = s.mem (s.r 7 + BitVec.ofNat 64 (2 * j + i)) := fun i => by
    rw [m3, M2, r3, R2 7 (by decide), R2 2 (by decide), h2, at2 j hj, BitVec.add_assoc, ← BitVec.ofNat_add]
  have S1 := eight (t2.v 0) (mk 8 32 fun i => t2.mem (t2.r 12 + BitVec.ofNat 64 i)) (t4.v 3) (kq s.mem (s.r 7) j) (w8 s.mem (s.r 12))
    (fun h => (s.mem (s.r 7 + BitVec.ofNat 64 (2 * j + h)) &&& 15#8).setWidth 32) (fun i hi => by rw [Q i hi]; exact Nat.le_trans (le3 _) (by decide)) (fun i hi => by rw [Q i hi]; rfl) Y (fun k hk => by
      rw [a4, and_lanes _ _ hk, words_lane _ hk, V3 10 (by decide), k10 k hk, scale16, Z])
  have S2 := eight (t2.v 9) (mk 8 32 fun i => t2.mem (t2.r 12 + BitVec.ofNat 64 i)) (t4.v 2) (fun _ => 1#32) (w8 s.mem (s.r 12))
    (fun h => - (s.mem (s.r 7 + BitVec.ofNat 64 (2 * j + h)) >>> 4).setWidth 32) (fun i hi => by rw [V2 9 (by decide), k9 i hi]; decide) (fun i hi => by rw [V2 9 (by decide), k9 i hi]; rfl) Y (fun k hk => by
      rw [b4, lane_mk (by decide) _ hk (by omega), lane_mk (by decide) _ hk (by omega), words_lane _ hk, V3 11 (by decide), k11, lane_zero, show (0 : BitVec 16) = 0#16 from rfl, least16, Z])
  rw [v4 0 (by decide), a3, S1] at a5
  rw [v4 1 (by decide), b3, S2] at b5
  have F1 : isum (fun t => (s.mem (s.r 7 + BitVec.ofNat 64 (2 * j + t / 16)) &&& 15#8).setWidth 32 * (kq s.mem (s.r 7) j t * w8 s.mem (s.r 12) t)) 32 = isum (fun t => kscale s.mem (s.r 7) j t * kq s.mem (s.r 7) j t * w8 s.mem (s.r 12) t) 32 :=
    isum_congr fun t _ => (BitVec.mul_assoc _ _ _).symm
  have F2 : isum (fun t => - (s.mem (s.r 7 + BitVec.ofNat 64 (2 * j + t / 16)) >>> 4).setWidth 32 * (1#32 * w8 s.mem (s.r 12) t)) 32 = isum (fun t => - (kleast s.mem (s.r 7) j t * w8 s.mem (s.r 12) t)) 32 :=
    isum_congr fun t _ => by rw [BitVec.one_mul, BitVec.neg_mul]; rfl
  have acc : lane 32 (t8.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (kval E E.htof (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) j) := by
    rw [v8, a7, V6 7 (by decide), a6, b6, V6 6 (by decide), V5 5 (by decide), d5, d6, a5, b5, F1, F2, m6, m5, M4, r6, r5, R4 10 (by decide)]; rfl
  have K8 : ∀ q ∈ [5, 6, 8, 9, 10, 11], t8.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v8, v7 q (by simp [hq]), V6 q (by simp; omega)]
  have M8 := m8.trans M7
  have c2 : t8.r 2 = BitVec.ofNat 64 (j + 1) := by rw [c8.2.2, R7 2 (by decide), h2, at1 j hj]
  rw [low_wide', R7 2 (by decide), h2, at1 j hj] at p8
  simp only [at8 j hj] at p8
  have g := ((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8
  have R8 : ∀ q, q ∉ [0, 2, 10, 12] → t8.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r8 q (by simp [hq]), R7 q (by simp [hq])]
  have ka : ∀ u : State, (∀ q ∈ [8, 9, 10, 11], u.v q = s.v q) → KA u := fun u h => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h 8 (by decide)]; exact k8
    · rw [h 9 (by decide)]; exact k9
    · rw [h 10 (by decide)]; exact k10
    · rw [h 11 (by decide)]; exact k11
  by_cases h8 : j + 1 = 8
  · rw [ite_eq_left h8] at p8
    obtain ⟨t9, g9, p9, c9, r9, m9, v9⟩ := qkx_a8 E t8 p8
    have e6 : t8.r 6 = s.r 6 := R8 6 (by decide)
    have R9 : ∀ q, q ∉ [0, 2, 6, 7, 10, 12] → t9.r q = s.r q := fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [r9 q (by simp [hq]), R8 q (by simp [hq])]
    by_cases h0 : s.r 6 - 1 = 0
    · refine ⟨t9, g.trans g9, ⟨m9.trans M8, R9⟩, ka _ fun q hq => ?_, ?_, ?_, by rw [v9, acc], fun h => by omega, fun _ => ⟨by rw [c9.2, e6], fun _ => by rw [p9, e6, ite_eq_left h0], fun h => absurd h0 h⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [v9, K8 q (by simp; omega)]
      · rw [r9 12 (by decide), c8.1, R7 12 (by decide)]
      · rw [r9 10 (by decide), c8.2.1, R7 10 (by decide)]
    · obtain ⟨u, gu, pu, u2, ru, mu, vu, w5, w6⟩ := qkx_a9 E t9 (by rw [p9, e6, ite_eq_right h0])
      refine ⟨u, (g.trans g9).trans gu, ⟨(mu.trans m9).trans M8, fun q hq => ?_⟩, ka _ fun q hq => ?_, ?_, ?_, by rw [vu 7 (by decide), v9, acc], fun h => by omega,
        fun _ => ⟨by rw [ru 6 (by decide), c9.2, e6], fun h => absurd h h0, fun _ => ⟨pu, u2, by rw [ru 7 (by decide), c9.1, R8 7 (by decide)], by rw [w5, mu, ru 7 (by decide)], by rw [w6, mu, ru 7 (by decide)]⟩⟩⟩
      · have := R9 q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        rw [ru q (by simp [hq]), this]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [vu q (by simp; omega), v9, K8 q (by simp; omega)]
      · rw [ru 12 (by decide), r9 12 (by decide), c8.1, R7 12 (by decide)]
      · rw [ru 10 (by decide), r9 10 (by decide), c8.2.1, R7 10 (by decide)]
  · rw [ite_eq_right h8] at p8
    refine ⟨t8, g, ⟨M8, fun q hq => R8 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])⟩, ka _ fun q hq => K8 q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; simp; omega),
      by rw [c8.1, R7 12 (by decide)], by rw [c8.2.1, R7 10 (by decide)], acc, fun _ => ⟨p8, c2, R8 7 (by decide), R8 6 (by decide), ?_⟩, fun h => absurd h h8⟩
    exact ⟨by rw [K8 5 (by decide), M8, R8 7 (by decide), d5], by rw [K8 6 (by decide), M8, R8 7 (by decide), d6]⟩

/-! A part without AVX2: number by number. -/

theorem sh4 : ∀ t < 32, wide (low (BitVec.ofNat 64 t) >>> 4) = BitVec.ofNat 64 (t / 16) := by decide +kernel
theorem cnt3 : ∀ j < 8, (wide ((low (BitVec.ofNat 64 j) &&& 3) + (low (BitVec.ofNat 64 j) &&& 3))).toNat % 32 = 2 * (j % 4) := by decide +kernel
theorem inc32 : ∀ t < 32, wide (low (BitVec.ofNat 64 t) + 1) = BitVec.ofNat 64 (t + 1) := by decide +kernel
theorem at32 (t : Nat) (h : t < 32) : (BitVec.ofNat 64 (t + 1) = 32#64) = (t + 1 = 32) := by
  apply propext; constructor
  · intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
  · intro e; rw [e]
theorem low_byte8 (b : BitVec 8) : low (b.setWidth 64) = b.setWidth 32 := by revert b; decide +kernel
theorem bits2 : ∀ K < 8, ∀ b : BitVec 8, (b.setWidth 32 >>> K &&& 3 : BitVec 32) = ((b >>> K) &&& 3#8).setWidth 32 := by decide +kernel
theorem low4 : ∀ b : BitVec 8, (b.setWidth 32 &&& 15 : BitVec 32) = (b &&& 15#8).setWidth 32 := by decide +kernel
theorem high4 : ∀ b : BitVec 8, (b.setWidth 32 >>> 4 : BitVec 32) = (b >>> 4).setWidth 32 := by decide +kernel

structure Num (j : Nat) (s : State) (t : Nat) (u : State) : Prop where
  pc : u.pc = if t = 32 then 0x1dc else 0x18f
  same : Same [0, 1, 3, 8, 9, 11] s u
  v : u.v = s.v
  cnt : u.r 11 = BitVec.ofNat 64 t
  a : low (u.r 8) = isum (fun t => kscale s.mem (s.r 7) j t * kq s.mem (s.r 7) j t * w8 s.mem (s.r 12) t) t
  b : low (u.r 9) = isum (fun t => - (kleast s.mem (s.r 7) j t * w8 s.mem (s.r 12) t)) t

/-- The two sums of a part. -/
theorem nums (E : Env) (j : Nat) (hj : j < 8) (s : State) (hp : s.pc = 0x18f) (h2 : s.r 2 = BitVec.ofNat 64 j) (h8 : s.r 8 = 0) (h9 : s.r 9 = 0) (h11 : s.r 11 = 0) : ∃ u, Go (qkx E) s u ∧ Num j s 32 u := by
  refine loop (Num j s) 32 ?_ 32 (Nat.le_refl _) s ⟨hp, Same.refl _ _, rfl, by rw [h11]; rfl, by rw [h8]; rfl, by rw [h9]; rfl⟩
  intro t u ht hu
  obtain ⟨u1, g1, p1, a1, r1, m1, v1⟩ := qkx_i1 E u (by rw [hu.pc, ite_eq_right (by omega)])
  obtain ⟨u2, g2, p2, a2, r2, m2, v2⟩ := qkx_i2 E u1 p1
  obtain ⟨u3, g3, p3, a3, r3, m3, v3⟩ := qkx_i3 E u2 p2
  obtain ⟨u4, g4, p4, a4, r4, m4, v4⟩ := qkx_i4 E u3 p3
  obtain ⟨u5, g5, p5, a5, r5, m5, v5⟩ := qkx_i5 E u4 p4
  obtain ⟨u6, g6, p6, a6, r6, m6, v6⟩ := qkx_i6 E u5 p5
  obtain ⟨u7, g7, p7, a7, r7, m7, v7⟩ := qkx_i7 E u6 p6
  have o2 : u.r 2 = BitVec.ofNat 64 j := (hu.same.r 2 (by decide)).trans h2
  have o7 : u.r 7 = s.r 7 := hu.same.r 7 (by decide)
  have o12 : u.r 12 = s.r 12 := hu.same.r 12 (by decide)
  have R1 : ∀ q, q ∉ [0, 1, 3] → u4.r q = u.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r4 q (by simp [hq]), r3 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq])]
  have z : u4.r 3 = (s.mem (s.r 7 + BitVec.ofNat 64 (2 * j + t / 16))).setWidth 64 := by
    rw [r4 3 (by decide), r3 3 (by decide), r2 3 (by decide), a1, hu.cnt, sh4 t ht, o2, at2 j hj, o7, hu.same.mem, ← BitVec.ofNat_add, Nat.add_comm]
  have n : u3.r 0 = wide (kq s.mem (s.r 7) j t) := by
    have e : s.r 7 + (BitVec.ofNat 64 t + BitVec.ofNat 64 (32 * (j / 4))) + 16 = s.r 7 + BitVec.ofNat 64 (16 + 32 * (j / 4) + t) := by
      simp only [BitVec.ofNat_add]; rw [show (16 : W) = BitVec.ofNat 64 16 from rfl]; ac_rfl
    rw [a3, a2, r2 2 (by decide), r1 2 (by decide), o2, cnt3 j hj, low_byte8, bits2 _ (by omega), r1 7 (by decide), r1 11 (by decide), o7, hu.cnt, at4 j hj, m1, hu.same.mem, e]; rfl
  have w : (u4.mem (u4.r 12 + u4.r 11)).signExtend 32 = w8 s.mem (s.r 12) t := by
    rw [m4, m3, m2, m1, hu.same.mem, R1 12 (by decide), R1 11 (by decide), o12, hu.cnt]; rfl
  have k : u4.r 0 = wide (kscale s.mem (s.r 7) j t * kq s.mem (s.r 7) j t) := by
    have z3 : u3.r 3 = u4.r 3 := (r4 3 (by decide)).symm
    rw [a4, n, z3, z, low_byte8, low4, low_wide', BitVec.mul_comm]; rfl
  have c11 : u7.r 11 = BitVec.ofNat 64 (t + 1) := by rw [a7, r6 11 (by decide), r5 11 (by decide), R1 11 (by decide), hu.cnt, inc32 t ht]
  refine ⟨u7, (((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7, ?_, ⟨?_, fun q hq => ?_⟩, by rw [v7, v6, v5, v4, v3, v2, v1, hu.v], c11, ?_, ?_⟩
  · rw [low_wide', ← a7, c11] at p7
    simp only [at32 t ht] at p7
    exact p7
  · rw [m7, m6, m5, m4, m3, m2, m1, hu.same.mem]
  · have := hu.same.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7 q (by simp [hq]), r6 q (by simp [hq]), r5 q (by simp [hq]), R1 q (by simp [hq]), this]
  · rw [r7 8 (by decide), r6 8 (by decide), a5.2, low_wide', w, k, low_wide', R1 8 (by decide), hu.a]; rfl
  · rw [r7 9 (by decide), a6, low_wide', a5.1, low_wide', w, r5 3 (by decide), z, low_byte8, high4, r5 9 (by decide), R1 9 (by decide), hu.b, BitVec.sub_eq_add_neg]; rfl

theorem part_plain (E : Env) : Part (qkx E) E (kval E (soft E) fun x y => E.mul32 y x) 84 0x186 0x284 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] (fun s => lane 32 (s.v 8) 0 = 0x77800000#32) (fun _ _ _ => True) := by
  intro s j hj hp h2 k8 _
  obtain ⟨t0, g0, p0, z0, r0, m0, v0⟩ := qkx_e2 E s hp
  obtain ⟨t1, g1, n1⟩ := nums E j hj t0 p0 ((r0 2 (by decide)).trans h2) z0.1 z0.2.1 z0.2.2
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := qkx_f1 E t1 n1.pc
  have K2 : ∀ q ∈ [7, 8], t2.v q = s.v q := fun q hq => by rw [v2 q hq, n1.v, v0]
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := qkx_g E t2 (by rw [K2 8 (by decide)]; exact k8) p2
  obtain ⟨t4, g4, p4, r4, m4, v4, a4⟩ := qkx_f2 E t3 p3
  have K4 : ∀ q ∈ [7, 8], t4.v q = s.v q := fun q hq => by rw [v4 q (List.mem_cons_of_mem _ hq), v3 q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)), K2 q hq]
  obtain ⟨t5, g5, p5, r5, m5, v5, a5⟩ := qkx_h E t4 (by rw [K4 8 (by decide)]; exact k8) p4
  obtain ⟨t6, g6, p6, r6, m6, v6, a6⟩ := qkx_f3 E t5 p5
  obtain ⟨t7, g7, p7, c7, r7, m7, v7⟩ := qkx_f4 E t6 p6
  have R0 : ∀ q, q ∉ [0, 1, 3, 8, 9, 11] → t2.r q = s.r q := fun q hq => by
    have := n1.same.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r2, this, r0 q (by simp [hq])]
  have R6 : ∀ q, q ∉ [0, 1, 3, 8, 9, 11] → t6.r q = s.r q := fun q hq => by
    have := R0 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r6, r5 q (by simp [hq]), r4, r3 q (by simp [hq]), this]
  have M2 : t2.mem = s.mem := by rw [m2, n1.same.mem, m0]
  have M4 : t4.mem = s.mem := by rw [m4, m3, M2]
  have M7 : t7.mem = s.mem := by rw [m7, m6, m5, M4]
  have r47 : t4.r 7 = s.r 7 := by rw [r4, r3 7 (by decide), R0 7 (by decide)]
  have acc : lane 32 (t7.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (kval E (soft E) (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) j) := by
    have r5' : t5.r 10 = s.r 10 := by rw [← R6 10 (by decide), r6]
    rw [v7, a6, v5 7 (by decide), K4 7 (by decide), v5 0 (by decide), a4, v3 0 (by decide), a2.1, a3, v5 1 (by decide), v4 1 (by decide), v3 1 (by decide), a2.2, a5, n1.a, n1.b, r47, M4, M2, m5, M4, r5',
      R0 7 (by decide), m0, r0 7 (by decide), r0 12 (by decide)]; rfl
  have K7 : lane 32 (t7.v 8) 0 = 0x77800000#32 := by rw [v7, v6 8 (by decide), v5 8 (by decide), K4 8 (by decide)]; exact k8
  have c2 : t7.r 2 = BitVec.ofNat 64 (j + 1) := by rw [c7.2.2, R6 2 (by decide), h2, at1 j hj]
  rw [low_wide', R6 2 (by decide), h2, at1 j hj] at p7
  simp only [at8 j hj] at p7
  have g := ((((((g0.trans g1).trans g2).trans g3).trans g4).trans g5).trans g6).trans g7
  have R7 : ∀ q, q ∉ [0, 1, 2, 3, 8, 9, 10, 11, 12] → t7.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7 q (by simp [hq]), R6 q (by simp [hq])]
  have r12 : t7.r 12 = s.r 12 + 32 := by rw [c7.1, R6 12 (by decide)]
  have r10 : t7.r 10 = s.r 10 + 4 := by rw [c7.2.1, R6 10 (by decide)]
  by_cases h8 : j + 1 = 8
  · rw [ite_eq_left h8] at p7
    obtain ⟨t9, g9, p9, c9, r9, m9, v9⟩ := qkx_f5 E t7 p7
    have e6 : t7.r 6 = s.r 6 := R7 6 (by decide)
    have R9 : ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t9.r q = s.r q := fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [r9 q (by simp [hq]), R7 q (by simp [hq])]
    by_cases h0 : s.r 6 - 1 = 0
    · exact ⟨t9, g.trans g9, ⟨m9.trans M7, R9⟩, by show lane 32 (t9.v 8) 0 = _; rw [v9]; exact K7, by rw [r9 12 (by decide), r12], by rw [r9 10 (by decide), r10], by rw [v9, acc], fun h => by omega,
        fun _ => ⟨by rw [c9.2, e6], fun _ => by rw [p9, e6, ite_eq_left h0], fun h => absurd h0 h⟩⟩
    · obtain ⟨u, gu, pu, u2, ru, mu, vu⟩ := qkx_e1 E t9 (by rw [p9, e6, ite_eq_right h0])
      refine ⟨u, (g.trans g9).trans gu, ⟨(mu.trans m9).trans M7, fun q hq => ?_⟩, by show lane 32 (u.v 8) 0 = _; rw [vu, v9]; exact K7, by rw [ru 12 (by decide), r9 12 (by decide), r12], by rw [ru 10 (by decide), r9 10 (by decide), r10], by rw [vu, v9, acc],
        fun h => by omega, fun _ => ⟨by rw [ru 6 (by decide), c9.2, e6], fun h => absurd h h0, fun _ => ⟨pu, u2, by rw [ru 7 (by decide), c9.1, R7 7 (by decide)], trivial⟩⟩⟩
      have := R9 q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [ru q (by simp [hq]), this]
  · rw [ite_eq_right h8] at p7
    exact ⟨t7, g, ⟨M7, fun q hq => R7 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])⟩, K7, r12, r10, acc, fun _ => ⟨p7, c2, R7 7 (by decide), R7 6 (by decide), trivial⟩, fun h => absurd h h8⟩

/-! Both ways, from the beginning to the end. -/

theorem qkx_with (E : Env) (s : State) (hp : s.pc = 0x5e) : ∃ t, Go (qkx E) s t ∧ t.pc = 648 ∧ t.r 0 = wide (dotk E E.htof (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧
    ∀ q, q ∉ [0, 2, 6, 7, 10, 12] → t.r q = s.r q := by
  obtain ⟨t0, g0, p0, r0, m0, a0⟩ := qkx_b0 E s hp
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := qkx_b1 E t0 p0
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := qkx_b2 E t1 p1
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := qkx_b3 E t2 p2
  obtain ⟨u, g4, p4, r4, m4, v4, a4⟩ := qkx_b4 E t3 p3
  have g := (((g0.trans g1).trans g2).trans g3).trans g4
  have r : ∀ q, q ∉ [0] → u.r q = s.r q := fun q hq => by rw [r4, r3 q hq, r2 q hq, r1 q hq, r0]
  have m : u.mem = s.mem := by rw [m4, m3, m2, m1, m0]
  have k7 : lane 32 (u.v 7) 0 = 0 := by rw [v4 7 (by decide), v3 7 (by decide), v2 7 (by decide), v1 7 (by decide), a0]
  have K : ∀ w : State, (∀ q ∈ [8, 9, 10, 11], w.v q = u.v q) → KA w := fun w h => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h 8 (by decide), v4 8 (by decide), v3 8 (by decide), v2 8 (by decide)]; exact a1
    · rw [h 9 (by decide), v4 9 (by decide), v3 9 (by decide)]; exact a2
    · rw [h 10 (by decide), v4 10 (by decide)]; exact a3
    · rw [h 11 (by decide)]; exact a4
  have p4 : u.pc = if u.r 6 = 0 then 0x162 else 0x9a := by rw [p4, r4]
  have done : ∀ w, Go (qkx E) u w → w.pc = 0x162 → Same [0, 2, 6, 7, 10, 12] u w → lane 32 (w.v 7) 0 = dotk E E.htof (fun x y => E.mul32 y x) u.mem (u.r 7) (u.r 12) (u.r 10) (u.r 6).toNat →
      ∃ t, Go (qkx E) s t ∧ t.pc = 648 ∧ t.r 0 = wide (dotk E E.htof (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 2, 6, 7, 10, 12] → t.r q = s.r q := fun w gw pw kw zw => by
    obtain ⟨z, gz, pz, xz, rz, mz⟩ := qkx_b5 E w pw
    refine ⟨z, (g.trans gw).trans gz, pz, by rw [xz, zw, m, r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)], by rw [mz, kw.mem, m], fun q hq => ?_⟩
    have := kw.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rz q (by simp [hq]), this, r q (by simp [hq])]
  by_cases h : u.r 6 = 0
  · refine done u (.refl u) (by rw [p4, ite_eq_left h]) (Same.refl _ u) ?_
    rw [k7, h]; rfl
  · obtain ⟨b, gb, pb, b2, rb, mb, vb, w5, w6⟩ := qkx_a9 E u (by rw [p4, ite_eq_right h])
    obtain ⟨w, gw, pw, kw, zw⟩ := parts (part_avx E) b pb b2 (by rw [rb 6 (by decide)]; exact h) (K b fun q hq => vb q (List.mem_cons_of_mem _ hq)) ⟨by rw [w5, mb, rb 7 (by decide)], by rw [w6, mb, rb 7 (by decide)]⟩
    refine done w (gb.trans gw) pw ⟨kw.mem.trans mb, fun q hq => ?_⟩ ?_
    · have := kw.r q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [this, rb q (by simp [hq])]
    · rw [zw, vb 7 (by decide), k7, mb, rb 7 (by decide), rb 12 (by decide), rb 10 (by decide), rb 6 (by decide)]; rfl

theorem qkx_without (E : Env) (s : State) (hp : s.pc = 0x16e) : ∃ t, Go (qkx E) s t ∧ t.pc = 648 ∧ t.r 0 = wide (dotk E (soft E) (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧
    ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := by
  obtain ⟨u, g, p, r, m, k7, k8⟩ := qkx_e0 E s hp
  have p : u.pc = if u.r 6 = 0 then 0x284 else 0x184 := by rw [p, r 6 (by decide)]
  have done : ∀ w, Go (qkx E) u w → w.pc = 0x284 → Same [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] u w → lane 32 (w.v 7) 0 = dotk E (soft E) (fun x y => E.mul32 y x) u.mem (u.r 7) (u.r 12) (u.r 10) (u.r 6).toNat →
      ∃ t, Go (qkx E) s t ∧ t.pc = 648 ∧ t.r 0 = wide (dotk E (soft E) (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := fun w gw pw kw zw => by
    obtain ⟨z, gz, pz, xz, rz, mz⟩ := qkx_f6 E w pw
    refine ⟨z, (g.trans gw).trans gz, pz, by rw [xz, zw, m, r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)], by rw [mz, kw.mem, m], fun q hq => ?_⟩
    have := kw.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rz q (by simp [hq]), this, r q (by simp [hq])]
  by_cases h : u.r 6 = 0
  · refine done u (.refl u) (by rw [p, ite_eq_left h]) (Same.refl _ u) ?_
    rw [k7, h]; rfl
  · obtain ⟨b, gb, pb, b2, rb, mb, vb⟩ := qkx_e1 E u (by rw [p, ite_eq_right h])
    obtain ⟨w, gw, pw, kw, zw⟩ := parts (part_plain E) b pb b2 (by rw [rb 6 (by decide)]; exact h) (by rw [vb]; exact k8) trivial
    refine done w (gb.trans gw) pw ⟨kw.mem.trans mb, fun q hq => ?_⟩ ?_
    · have := kw.r q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [this, rb q (by simp [hq])]
    · rw [zw, vb, k7, mb, rb 7 (by decide), rb 12 (by decide), rb 10 (by decide), rb 6 (by decide)]; rfl

/-- The loop of `dot` over blocks of Q2_K on x86-64, wherever it is run from: rdi holds where the first block is, r12 where the numbers of b are, r10 their scales, rsi how many blocks
there are. It comes to its end; rax is `dotk` of them, whatever the operations on numbers with a point give and whatever `cpuid` answers: with AVX2 the instruction makes 32 bits
of 16 (`htof`), without it a multiplication does (`soft`). Of the memory only the 4 bytes at 0x7ffffc may have changed (none of the numbers lies there), of the registers those of the
list and the vectors. -/
theorem dot_q2k_x86 (E : Env) (s : State) (hp : s.pc = 0) (ha : ∀ i < 84 * (s.r 6).toNat, 4 ≤ (s.r 7 + BitVec.ofNat 64 i - 0x7ffffc).toNat) (hb : ∀ i < 256 * (s.r 6).toNat, 4 ≤ (s.r 12 + BitVec.ofNat 64 i - 0x7ffffc).toNat)
    (hsb : ∀ i < 32 * (s.r 6).toNat, 4 ≤ (s.r 10 + BitVec.ofNat 64 i - 0x7ffffc).toNat) :
    ∃ t cvt, (cvt = E.htof ∨ cvt = soft E) ∧ Go (qkx E) s t ∧ t.pc = 648 ∧ t.r 0 = wide (dotk E cvt (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧
      (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := by
  obtain ⟨t, g, c, _, mt, r⟩ := qkx_begins E s hp
  have same : ∀ cvt, dotk E cvt (fun x y => E.mul32 y x) t.mem (t.r 7) (t.r 12) (t.r 10) (t.r 6).toNat = dotk E cvt (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat := fun cvt => by
    rw [r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)]
    exact dotk_congr E cvt _ (fun i hi => mt _ (ha i hi)) (fun i hi => mt _ (hb i hi)) fun i hi => mt _ (hsb i hi)
  rcases c with c | c
  · obtain ⟨w, gw, pw, xw, mw, rw'⟩ := qkx_with E t c
    refine ⟨w, E.htof, .inl rfl, g.trans gw, pw, by rw [xw, same], fun x hx => by rw [mw, mt x hx], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rw' q (by simp [hq]), r q (by simp [hq])]
  · obtain ⟨w, gw, pw, xw, mw, rw'⟩ := qkx_without E t c
    refine ⟨w, soft E, .inr rfl, g.trans gw, pw, by rw [xw, same], fun x hx => by rw [mw, mt x hx], fun q hq => ?_⟩
    have := rw' q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [this, r q (by simp [hq])]

end Ki.Vec
