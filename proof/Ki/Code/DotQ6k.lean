import Ki.Code.DotQ6kTab
/-! The loop of `dot` over blocks of Q6_K on x86-64: a part of 32 numbers, both ways from the beginning to the end (`dot_q6k_x86`). The way from part to part is that of Q2_K. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace Ki.Vec

theorem getLsbD48 (j : Nat) (hj : j < 8) : (48#8).getLsbD j = decide (4 ≤ j ∧ j < 6) := by
  have : ∀ j < 8, (48#8).getLsbD j = decide (4 ≤ j ∧ j < 6) := by decide
  exact this j hj
/-- The high two bits, moved to where they belong. -/
theorem high2 (x : BitVec 256) (K : Nat) (hK : K ≤ 6) {i : Nat} (hi : i < 32) :
    lane 8 (mk 16 16 fun j => lane 16 (mk 16 16 fun j => lane 16 x j >>> K) j <<< 4) i &&& 48#8 = ((lane 8 x i >>> K) <<< 4) &&& 48#8 := by
  rw [lane_8_16 (n := 16) _ hi (by omega), lane_mk (by decide) _ (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, getLsbD48 j hj]
  by_cases h4 : 4 ≤ j ∧ j < 6
  · have a1 : 8 * (i % 2) + j < 16 := by omega
    have a2 : ¬ 8 * (i % 2) + j < 4 := by omega
    have a3 : K + (8 * (i % 2) + j - 4) < 16 := by omega
    have a4 : i / 2 * 16 + (K + (8 * (i % 2) + j - 4)) = i * 8 + (K + (j - 4)) := by omega
    have a5 : K + (j - 4) < 8 := by omega
    have a6 : ¬ j < 4 := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, lane, hj, a1, a2, a3, a4, a5, a6, decide_true, decide_false, Bool.true_and, Bool.not_false]
  · simp only [h4, decide_false, Bool.and_false]
theorem and48 : ∀ v : BitVec 8, v &&& 48#8 = 0#8 ∨ v &&& 48#8 = 16#8 ∨ v &&& 48#8 = 32#8 ∨ v &&& 48#8 = 48#8 := by decide +kernel
theorem le63' : ∀ n : BitVec 8, ((n &&& 15#8) ||| 0#8).toNat ≤ 63 ∧ ((n &&& 15#8) ||| 16#8).toNat ≤ 63 ∧ ((n &&& 15#8) ||| 32#8).toNat ≤ 63 ∧ ((n &&& 15#8) ||| 48#8).toNat ≤ 63 := by decide +kernel
theorem le63 (n g : BitVec 8) : ((n &&& 15#8) ||| (g &&& 48#8)).toNat ≤ 63 := by
  have := le63' n
  rcases and48 g with e | e | e | e <;> rw [e]
  · exact this.1
  · exact this.2.1
  · exact this.2.2.1
  · exact this.2.2.2
theorem small63 (u y : BitVec 8) (h : u.toNat ≤ 63) : -8064 ≤ (u.toNat : Int) * y.toInt ∧ (u.toNat : Int) * y.toInt ≤ 8064 := by
  have h1 := y.toInt_lt; have h2 := y.le_toInt
  have : ((u.toNat : Int) * y.toInt).natAbs ≤ 63 * 128 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  omega
/-- Two products less 32 times the same, in 16 bits: nothing is cut off. -/
theorem pair63 (u u' z y y' : BitVec 8) (h : u.toNat ≤ 63) (h' : u'.toNat ≤ 63) (hz : z.toNat ≤ 31 + 1) :
    (BitVec.ofInt 16 (max (-32768) (min 32767 ((u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt))) - BitVec.ofInt 16 (max (-32768) (min 32767 ((z.toNat : Int) * y.toInt + (z.toNat : Int) * y'.toInt)))).signExtend 32 =
      (u.setWidth 32 - z.setWidth 32) * y.signExtend 32 + (u'.setWidth 32 - z.setWidth 32) * y'.signExtend 32 := by
  have b : ∀ y : BitVec 8, -4096 ≤ (z.toNat : Int) * y.toInt ∧ (z.toNat : Int) * y.toInt ≤ 4096 := fun y => by
    have h1 := y.toInt_lt; have h2 := y.le_toInt
    have : ((z.toNat : Int) * y.toInt).natAbs ≤ 32 * 128 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have a1 := small63 u y h; have a2 := small63 u' y' h'; have a3 := b y; have a4 := b y'
  have e1 : max (-32768) (min 32767 ((u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt)) = (u.toNat : Int) * y.toInt + (u'.toNat : Int) * y'.toInt := by omega
  have e2 : max (-32768) (min 32767 ((z.toNat : Int) * y.toInt + (z.toNat : Int) * y'.toInt)) = (z.toNat : Int) * y.toInt + (z.toNat : Int) * y'.toInt := by omega
  rw [e1, e2, ← ofInt_sub, sext_ofInt _ (by omega) (by omega), zext_int, zext_int, zext_int, sext_int, sext_int, ← ofInt_sub, ← ofInt_sub, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  congr 1
  rw [Int.sub_mul, Int.sub_mul]
  omega

/-- The eight lanes of `pmaddwd` over the differences: the sum of 32 products, each times the scale of its half. -/
theorem eight6 (x o y z : BitVec 256) (u b : Nat → BitVec 32) (c : Nat → BitVec 32) (hx : ∀ i < 32, (lane 8 x i).toNat ≤ 63) (ho : ∀ i < 32, lane 8 o i = 32#8) (hu : ∀ i < 32, (lane 8 x i).setWidth 32 = u i)
    (hb : ∀ i < 32, (lane 8 y i).signExtend 32 = b i) (hz : ∀ k < 16, (lane 16 z k).signExtend 32 = c (k / 8)) (v : BitVec 256) (hv : v = mk 16 16 fun i => lane 16 (maddub x y) i - lane 16 (maddub o y) i) :
    (lane 32 (madd 8 v z) 0 + lane 32 (madd 8 v z) 1) + (lane 32 (madd 8 v z) 2 + lane 32 (madd 8 v z) 3) + (lane 32 (madd 8 v z) 4 + lane 32 (madd 8 v z) 5) + (lane 32 (madd 8 v z) 6 + lane 32 (madd 8 v z) 7) =
      isum (fun t => c (t / 16) * ((u t - 32#32) * b t)) 32 := by
  have w : ∀ k < 16, (lane 16 v k).signExtend 32 * (lane 16 z k).signExtend 32 = quad (fun t => c (t / 16) * ((u t - 32#32) * b t)) k := fun k hk => by
    rw [hv, lane_mk (by decide) _ hk (by omega), maddub, maddub, lane_mk (by decide) _ hk (by omega), lane_mk (by decide) _ hk (by omega), ho _ (by omega), ho _ (by omega),
      pair63 _ _ _ _ _ (hx _ (by omega)) (hx _ (by omega)) (by decide), hz k hk, hu _ (by omega), hu _ (by omega), hb _ (by omega), hb _ (by omega)]
    simp only [quad]
    rw [show 2 * k / 16 = k / 8 by omega, show (2 * k + 1) / 16 = k / 8 by omega, BitVec.mul_comm, BitVec.mul_add]
    rfl
  have m : ∀ j < 8, lane 32 (madd 8 v z) j = quad (fun t => c (t / 16) * ((u t - 32#32) * b t)) (2 * j) + quad (fun t => c (t / 16) * ((u t - 32#32) * b t)) (2 * j + 1) := fun j hj => by
    rw [madd, lane_mk (by decide) _ hj (by omega), w _ (by omega), w _ (by omega)]
  rw [m 0 (by omega), m 1 (by omega), m 2 (by omega), m 3 (by omega), m 4 (by omega), m 5 (by omega), m 6 (by omega), m 7 (by omega)]
  generalize (fun t => c (t / 16) * ((u t - 32#32) * b t)) = f
  rw [← sum32 f (fun k => quad f k + quad f (4 + k) + quad f (8 + k) + quad f (12 + k)) fun _ _ => rfl]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  ac_rfl
theorem swords_lane (z : Nat → BitVec 8) {k : Nat} (hk : k < 16) : lane 16 (swords z) k = (z (k / 8)).signExtend 16 := by
  have low16 : ∀ x : BitVec 8, (x.signExtend 64).extractLsb' (16 * 0) 16 = x.signExtend 16 := by decide +kernel
  have b : ∀ i < 4, lane 16 (mk 64 4 fun i => lane 64 (mk 64 2 fun i => (z i).signExtend 64) (pick [0, 0, 1, 1] i)) (4 * i + 0) = (z (i / 2)).signExtend 16 := fun i hi => by
    rw [lane_16_64 _ i 0 hi (by omega) (by omega)]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [pick] <;> rw [lane_mk (by decide) _ (by omega) (by omega), low16]
  unfold swords
  simp only
  rw [lane_mk (by decide) _ hk (by omega)]
  by_cases h : k % 8 < 4
  · rw [ite_eq_left h, lane_mk (by decide) _ hk (by omega), ite_eq_left h, show k / 8 * 8 = 4 * (2 * (k / 8)) + 0 by omega, b _ (by omega)]
    congr 2; omega
  · have h' : ¬ (k / 8 * 8 + 4) % 8 < 4 := by omega
    rw [ite_eq_right h, lane_mk (by decide) _ (by omega) (by omega), ite_eq_right h', show k / 8 * 8 + 4 = 4 * (2 * (k / 8) + 1) + 0 by omega, b _ (by omega)]
    congr 2; omega

theorem sext16 : ∀ b : BitVec 8, (b.signExtend 16).signExtend 32 = b.signExtend 32 := by decide +kernel

theorem low6 : ∀ j < 8, wide ((low (BitVec.ofNat 64 j) &&& 4) <<< 4) + wide ((low (BitVec.ofNat 64 j) &&& 1) <<< 5) = BitVec.ofNat 64 (64 * (j / 4) + 32 * (j % 2)) := by decide +kernel
theorem half6 : ∀ j < 8, (((low (BitVec.ofNat 64 j) &&& 2) + (low (BitVec.ofNat 64 j) &&& 2) : BitVec 32).setWidth 64).toNat = 4 * (j % 4 / 2) := by decide +kernel
theorem half6' : ∀ j < 8, (wide ((low (BitVec.ofNat 64 j) &&& 2) + (low (BitVec.ofNat 64 j) &&& 2))).toNat % 32 = 4 * (j % 4 / 2) := by decide +kernel
theorem q6_lo (a : W) (j i : Nat) : a + BitVec.ofNat 64 (64 * (j / 4) + 32 * (j % 2)) + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (64 * (j / 4) + 32 * (j % 2) + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
theorem q6_hi (a : W) (j i : Nat) : a + BitVec.ofNat 64 (32 * (j / 4)) + 128 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (128 + 32 * (j / 4) + i) := by
  simp only [BitVec.ofNat_add]; rw [show (128 : W) = BitVec.ofNat 64 128 from rfl]; ac_rfl
theorem q6_sc (a : W) (j : Nat) (hj : j < 8) (i : Nat) : a + BitVec.ofNat 64 j * 2 + 192 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (192 + (2 * j + i)) := by
  rw [at2 j hj]; simp only [BitVec.ofNat_add]; rw [show (192 : W) = BitVec.ofNat 64 192 from rfl]; ac_rfl

def K6 (s : State) : Prop := (∀ i < 32, lane 8 (s.v 8) i = 15#8) ∧ (∀ i < 32, lane 8 (s.v 9) i = 32#8) ∧ ∀ i < 32, lane 8 (s.v 10) i = 48#8
def D6 (E : Env) (m : W → BitVec 8) (a : W) (s : State) : Prop := lane 32 (s.v 5) 0 = E.htof (ld m (a + 208) 2)

theorem part6_avx (E : Env) : Part (q6x E) E (k6val E E.htof fun x y => E.mul32 y x) 210 0xa7 0x177 [0, 1, 2, 6, 7, 10, 12] K6 (D6 E) := by
  intro s j hj hp h2 hK hD
  obtain ⟨k8, k9, k10⟩ := hK
  have d5 : lane 32 (s.v 5) 0 = E.htof (ld s.mem (s.r 7 + 208) 2) := hD
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := q6x_a1 E s hp
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q6x_a2 E t1 p1
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := q6x_a3 E t2 p2
  obtain ⟨t4, g4, p4, r4, m4, v4, a4⟩ := q6x_a4 E t3 p3
  obtain ⟨t5, g5, p5, r5, m5, v5, a5⟩ := q6x_a5 E t4 p4
  obtain ⟨t6, g6, p6, r6, m6, v6, a6⟩ := q6x_a6 E t5 p5
  obtain ⟨t7, g7, p7, r7, m7, v7, a7⟩ := q6x_a7 E t6 p6
  obtain ⟨t8, g8, p8, c8, r8, m8, v8⟩ := q6x_a8 E t7 p7
  have R2 : ∀ q, q ∉ [0, 1] → t2.r q = s.r q := fun q hq => by
    have := r1 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r2 q (by simp [hq]), this]
  have R3 : ∀ q, q ∉ [0, 1] → t3.r q = s.r q := fun q hq => by
    have := R2 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r3 q (by simp [hq]), this]
  have R7 : ∀ q, q ∉ [0, 1] → t7.r q = s.r q := fun q hq => by rw [r7, r6, r5, r4, R3 q hq]
  have M2 := m2.trans m1; have M3 := m3.trans M2; have M6 := ((m6.trans m5).trans m4).trans M3; have M7 := m7.trans M6
  have H : ∀ q ∈ [5, 7, 8, 9, 10], q ∈ [0, 5, 7, 8, 9, 10] := by decide
  have V2 : ∀ q ∈ [5, 7, 8, 9, 10], t2.v q = s.v q := fun q hq => (v2 q hq).trans (v1 q hq)
  have V3 : ∀ q ∈ [5, 7, 8, 9, 10], t3.v q = s.v q := fun q hq => (v3 q (H q hq)).trans (V2 q hq)
  have V6 : ∀ q ∈ [5, 7, 8, 9, 10], t6.v q = s.v q := fun q hq => by rw [v6 q hq, v5 q hq, v4 q hq, V3 q hq]
  have Q : ∀ i < 32, lane 8 (mk 8 32 fun i => lane 8 (t3.v 0) i ||| lane 8 (t3.v 2) i) i = k6q s.mem (s.r 7) j i := fun i hi => by
    rw [lane_mk (by decide) _ hi (by omega), v3 0 (by decide), a2 i hi, v1 8 (by decide), k8 i hi, r1 2 (by decide), h2, lane_64_32, half6 j hj, down15 _ _ (by omega) hi, a1 i hi, h2, low6 j hj, q6_lo,
      a3 i hi, V2 10 (by decide), k10 i hi, R2 2 (by decide), h2, lane_64_32, at3 j hj, high2 _ _ (by omega) hi, lane_mk (by decide) _ hi (by omega), M2, R2 7 (by decide), at4 j hj, q6_hi]
    rfl
  have Y : ∀ i < 32, (lane 8 (mk 8 32 fun i => t3.mem (t3.r 12 + BitVec.ofNat 64 i)) i).signExtend 32 = w8 s.mem (s.r 12) i := fun i hi => by
    rw [lane_mk (by decide) _ hi (by omega), M3, R3 12 (by decide)]; rfl
  have S1 := eight6 _ (t3.v 9) _ (swords fun i => t4.mem (t4.r 7 + t4.r 2 * 2 + 192 + BitVec.ofNat 64 i)) (fun t => (k6q s.mem (s.r 7) j t).setWidth 32) (w8 s.mem (s.r 12))
    (fun h => (s.mem (s.r 7 + BitVec.ofNat 64 (192 + (2 * j + h)))).signExtend 32) (fun i hi => by rw [Q i hi]; exact le63 _ _) (fun i hi => by rw [V3 9 (by decide), k9 i hi]) (fun i hi => by rw [Q i hi]) Y (fun k hk => by
      rw [swords_lane _ hk, sext16, m4, M3, r4, R3 7 (by decide), R3 2 (by decide), h2, q6_sc _ _ hj]) _ a4
  rw [a5, S1] at a6
  have acc : lane 32 (t8.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (k6val E E.htof (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) j) := by
    rw [v8, a7, V6 7 (by decide), V6 5 (by decide), d5, a6, M6, ← r7, R7 10 (by decide)]; rfl
  have K8 : ∀ q ∈ [5, 8, 9, 10], t8.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v8, v7 q (by simp [hq]), V6 q (by simp; omega)]
  have M8 := m8.trans M7
  have c2 : t8.r 2 = BitVec.ofNat 64 (j + 1) := by rw [c8.2.2, R7 2 (by decide), h2, at1 j hj]
  rw [low_wide', R7 2 (by decide), h2, at1 j hj] at p8
  simp only [at8 j hj] at p8
  have g := ((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8
  have R8 : ∀ q, q ∉ [0, 1, 2, 10, 12] → t8.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r8 q (by simp [hq]), R7 q (by simp [hq])]
  have ka : ∀ u : State, (∀ q ∈ [8, 9, 10], u.v q = s.v q) → K6 u := fun u h => by
    refine ⟨?_, ?_, ?_⟩
    · rw [h 8 (by decide)]; exact k8
    · rw [h 9 (by decide)]; exact k9
    · rw [h 10 (by decide)]; exact k10
  by_cases h8 : j + 1 = 8
  · rw [ite_eq_left h8] at p8
    obtain ⟨t9, g9, p9, c9, r9, m9, v9⟩ := q6x_aA E t8 p8
    have e6 : t8.r 6 = s.r 6 := R8 6 (by decide)
    have R9 : ∀ q, q ∉ [0, 1, 2, 6, 7, 10, 12] → t9.r q = s.r q := fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [r9 q (by simp [hq]), R8 q (by simp [hq])]
    by_cases h0 : s.r 6 - 1 = 0
    · refine ⟨t9, g.trans g9, ⟨m9.trans M8, R9⟩, ka _ fun q hq => ?_, ?_, ?_, by rw [v9, acc], fun h => by omega, fun _ => ⟨by rw [c9.2, e6], fun _ => by rw [p9, e6, ite_eq_left h0], fun h => absurd h0 h⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [v9, K8 q (by simp; omega)]
      · rw [r9 12 (by decide), c8.1, R7 12 (by decide)]
      · rw [r9 10 (by decide), c8.2.1, R7 10 (by decide)]
    · obtain ⟨u, gu, pu, u2, ru, mu, vu, w5⟩ := q6x_a9 E t9 (by rw [p9, e6, ite_eq_right h0])
      refine ⟨u, (g.trans g9).trans gu, ⟨(mu.trans m9).trans M8, fun q hq => ?_⟩, ka _ fun q hq => ?_, ?_, ?_, by rw [vu 7 (by decide), v9, acc], fun h => by omega,
        fun _ => ⟨by rw [ru 6 (by decide), c9.2, e6], fun h => absurd h h0, fun _ => ⟨pu, u2, by rw [ru 7 (by decide), c9.1, R8 7 (by decide)], by show lane 32 (u.v 5) 0 = _; rw [w5, mu, ru 7 (by decide)]⟩⟩⟩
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
    show lane 32 (t8.v 5) 0 = _
    rw [K8 5 (by decide), M8, R8 7 (by decide), d5]

/-! A part without AVX2: number by number. -/

theorem bits48 : ∀ K : Nat, K < 8 → ∀ b : BitVec 8, ((b.setWidth 32 >>> K) <<< 4 &&& 48 : BitVec 32) = (((b >>> K) <<< 4) &&& 48#8).setWidth 32 := by decide +kernel

structure Num6 (j : Nat) (s : State) (t : Nat) (u : State) : Prop where
  pc : u.pc = if t = 32 then 0x219 else 0x1a1
  same : Same [0, 1, 8, 9, 11] s u
  v : u.v = s.v
  cnt : u.r 11 = BitVec.ofNat 64 t
  a : low (u.r 8) = isum (fun t => (s.mem (s.r 7 + BitVec.ofNat 64 (192 + (2 * j + t / 16)))).signExtend 32 * (((k6q s.mem (s.r 7) j t).setWidth 32 - 32#32) * w8 s.mem (s.r 12) t)) t

theorem nums6 (E : Env) (j : Nat) (hj : j < 8) (s : State) (hp : s.pc = 0x1a1) (h2 : s.r 2 = BitVec.ofNat 64 j) (h8 : s.r 8 = 0) (h11 : s.r 11 = 0) : ∃ u, Go (q6x E) s u ∧ Num6 j s 32 u := by
  refine loop (Num6 j s) 32 ?_ 32 (Nat.le_refl _) s ⟨hp, Same.refl _ _, rfl, by rw [h11]; rfl, by rw [h8]; rfl⟩
  intro t u ht hu
  obtain ⟨u1, g1, p1, a1, r1, m1, v1⟩ := q6x_i1 E u (by rw [hu.pc, ite_eq_right (by omega)])
  obtain ⟨u2, g2, p2, a2, r2, m2, v2⟩ := q6x_i2 E u1 p1
  obtain ⟨u3, g3, p3, a3, r3, m3, v3⟩ := q6x_i3 E u2 p2
  obtain ⟨u4, g4, p4, a4, r4, m4, v4⟩ := q6x_i4 E u3 p3
  obtain ⟨u5, g5, p5, a5, r5, m5, v5⟩ := q6x_i5 E u4 p4
  obtain ⟨u6, g6, p6, a6, r6, m6, v6⟩ := q6x_i6 E u5 p5
  obtain ⟨u7, g7, p7, a7, r7, m7, v7⟩ := q6x_i7 E u6 p6
  have o2 : u.r 2 = BitVec.ofNat 64 j := (hu.same.r 2 (by decide)).trans h2
  have o7 : u.r 7 = s.r 7 := hu.same.r 7 (by decide)
  have o12 : u.r 12 = s.r 12 := hu.same.r 12 (by decide)
  have R2 : ∀ q, q ∉ [0, 1, 9] → u2.r q = u.r q := fun q hq => by
    have := r2 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [this, r1 q (by simp [hq])]
  have R5 : ∀ q, q ∉ [0, 1, 9] → u5.r q = u.r q := fun q hq => by
    have := R2 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r5 q (by simp [hq]), r4 q (by simp [hq]), r3 q (by simp [hq]), this]
  have R4 : ∀ q, q ∉ [0, 1, 9] → u4.r q = u.r q := fun q hq => by
    have := R5 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [← this, r5 q (by simp [hq])]
  have M1 := m1.trans hu.same.mem; have M2 := m2.trans M1; have M4 := (m4.trans m3).trans M2; have M5 := m5.trans M4
  have n : low (u2.r 9) = ((s.mem (s.r 7 + BitVec.ofNat 64 (64 * (j / 4) + 32 * (j % 2) + t)) >>> (4 * (j % 4 / 2))) &&& 15#8).setWidth 32 := by
    rw [a2, low_wide', r1 2 (by decide), o2, half6' j hj, a1, low_byte8, bits4 _ (by omega), o2, low6 j hj, hu.cnt, o7, ← BitVec.add_assoc, q6_lo, hu.same.mem]
  have w : low (u4.r 0) = (k6q s.mem (s.r 7) j t).setWidth 32 - 32#32 := by
    have e : s.r 7 + (BitVec.ofNat 64 t + BitVec.ofNat 64 (32 * (j / 4))) + 128 = s.r 7 + BitVec.ofNat 64 (128 + 32 * (j / 4) + t) := by rw [← q6_hi]; ac_rfl
    rw [a4, low_wide', r3 2 (by decide), R2 2 (by decide), o2, cnt3 j hj, a3, low_byte8, bits48 _ (by omega), R2 2 (by decide), o2, at4 j hj, R2 11 (by decide), hu.cnt, R2 7 (by decide), o7, e, M2, r3 9 (by decide), n, ← BitVec.setWidth_or,
      BitVec.or_comm]
    rfl
  have b : (u4.mem (u4.r 12 + u4.r 11)).signExtend 32 = w8 s.mem (s.r 12) t := by rw [M4, R4 12 (by decide), R4 11 (by decide), o12, hu.cnt]; rfl
  have z : (u5.mem (u5.r 7 + (wide (low (u5.r 11) >>> 4) + u5.r 2 * 2) + 192)).signExtend 32 = (s.mem (s.r 7 + BitVec.ofNat 64 (192 + (2 * j + t / 16)))).signExtend 32 := by
    rw [M5, R5 7 (by decide), R5 11 (by decide), R5 2 (by decide), o7, hu.cnt, o2, sh4 t ht, ← q6_sc _ _ hj]
    congr 2; ac_rfl
  have c11 : u7.r 11 = BitVec.ofNat 64 (t + 1) := by rw [a7, r6 11 (by decide), R5 11 (by decide), hu.cnt, inc32 t ht]
  refine ⟨u7, (((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7, ?_, ⟨(m7.trans m6).trans M5, fun q hq => ?_⟩, by rw [v7, v6, v5, v4, v3, v2, v1, hu.v], c11, ?_⟩
  · rw [low_wide', ← a7, c11] at p7
    simp only [at32 t ht] at p7
    exact p7
  · have := hu.same.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7 q (by simp [hq]), r6 q (by simp [hq]), R5 q (by simp [hq]), this]
  · rw [r7 8 (by decide), a6, low_wide', z, a5, low_wide', b, w, R5 8 (by decide), hu.a, BitVec.mul_comm _ (BitVec.signExtend 32 _)]; rfl

theorem part6_plain (E : Env) : Part (q6x E) E (k6val E (soft E) fun x y => E.mul32 y x) 210 0x19b 0x285 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] (fun s => lane 32 (s.v 8) 0 = 0x77800000#32) (fun _ _ _ => True) := by
  intro s j hj hp h2 k8 _
  obtain ⟨t0, g0, p0, z0, r0, m0, v0⟩ := q6x_e2 E s hp
  obtain ⟨t1, g1, n1⟩ := nums6 E j hj t0 p0 ((r0 2 (by decide)).trans h2) z0.1 z0.2
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q6x_f1 E t1 n1.pc
  have K2 : ∀ q ∈ [7, 8], t2.v q = s.v q := fun q hq => by rw [v2 q hq, n1.v, v0]
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := q6x_g E t2 (by rw [K2 8 (by decide)]; exact k8) p2
  obtain ⟨t6, g6, p6, r6, m6, v6, a6⟩ := q6x_f2 E t3 p3
  obtain ⟨t7, g7, p7, c7, r7, m7, v7⟩ := q6x_f4 E t6 p6
  have R0 : ∀ q, q ∉ [0, 1, 3, 8, 9, 11] → t2.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r2, n1.same.r q (by simp [hq]), r0 q (by simp [hq])]
  have R6 : ∀ q, q ∉ [0, 1, 3, 8, 9, 11] → t6.r q = s.r q := fun q hq => by
    have := R0 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r6, r3 q (by simp [hq]), this]
  have M2 : t2.mem = s.mem := by rw [m2, n1.same.mem, m0]
  have M7 : t7.mem = s.mem := by rw [m7, m6, m3, M2]
  have acc : lane 32 (t7.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (k6val E (soft E) (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) j) := by
    rw [v7, a6, v3 7 (by decide), K2 7 (by decide), v3 0 (by decide), a2, a3, n1.a, m3, M2, ← r6, R6 10 (by decide), R0 7 (by decide), m0, r0 7 (by decide), r0 12 (by decide)]; rfl
  have K7 : lane 32 (t7.v 8) 0 = 0x77800000#32 := by rw [v7, v6 8 (by decide), v3 8 (by decide), K2 8 (by decide)]; exact k8
  have c2 : t7.r 2 = BitVec.ofNat 64 (j + 1) := by rw [c7.2.2, R6 2 (by decide), h2, at1 j hj]
  rw [low_wide', R6 2 (by decide), h2, at1 j hj] at p7
  simp only [at8 j hj] at p7
  have g := ((((g0.trans g1).trans g2).trans g3).trans g6).trans g7
  have R7 : ∀ q, q ∉ [0, 1, 2, 3, 8, 9, 10, 11, 12] → t7.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7 q (by simp [hq]), R6 q (by simp [hq])]
  have r12 : t7.r 12 = s.r 12 + 32 := by rw [c7.1, R6 12 (by decide)]
  have r10 : t7.r 10 = s.r 10 + 4 := by rw [c7.2.1, R6 10 (by decide)]
  by_cases h8 : j + 1 = 8
  · rw [ite_eq_left h8] at p7
    obtain ⟨t9, g9, p9, c9, r9, m9, v9⟩ := q6x_f5 E t7 p7
    have e6 : t7.r 6 = s.r 6 := R7 6 (by decide)
    have R9 : ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t9.r q = s.r q := fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [r9 q (by simp [hq]), R7 q (by simp [hq])]
    by_cases h0 : s.r 6 - 1 = 0
    · exact ⟨t9, g.trans g9, ⟨m9.trans M7, R9⟩, by show lane 32 (t9.v 8) 0 = _; rw [v9]; exact K7, by rw [r9 12 (by decide), r12], by rw [r9 10 (by decide), r10], by rw [v9, acc], fun h => by omega,
        fun _ => ⟨by rw [c9.2, e6], fun _ => by rw [p9, e6, ite_eq_left h0], fun h => absurd h0 h⟩⟩
    · obtain ⟨u, gu, pu, u2, ru, mu, vu⟩ := q6x_e1 E t9 (by rw [p9, e6, ite_eq_right h0])
      refine ⟨u, (g.trans g9).trans gu, ⟨(mu.trans m9).trans M7, fun q hq => ?_⟩, by show lane 32 (u.v 8) 0 = _; rw [vu, v9]; exact K7, by rw [ru 12 (by decide), r9 12 (by decide), r12], by rw [ru 10 (by decide), r9 10 (by decide), r10], by rw [vu, v9, acc],
        fun h => by omega, fun _ => ⟨by rw [ru 6 (by decide), c9.2, e6], fun h => absurd h h0, fun _ => ⟨pu, u2, by rw [ru 7 (by decide), c9.1, R7 7 (by decide)], trivial⟩⟩⟩
      have := R9 q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [ru q (by simp [hq]), this]
  · rw [ite_eq_right h8] at p7
    exact ⟨t7, g, ⟨M7, fun q hq => R7 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])⟩, K7, r12, r10, acc, fun _ => ⟨p7, c2, R7 7 (by decide), R7 6 (by decide), trivial⟩, fun h => absurd h h8⟩

/-! Both ways, from the beginning to the end. -/

theorem q6x_with (E : Env) (s : State) (hp : s.pc = 0x5e) : ∃ t, Go (q6x E) s t ∧ t.pc = 649 ∧ t.r 0 = wide (dotk6 E E.htof (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧
    ∀ q, q ∉ [0, 1, 2, 6, 7, 10, 12] → t.r q = s.r q := by
  obtain ⟨t0, g0, p0, r0, m0, a0⟩ := q6x_b0 E s hp
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := q6x_b1 E t0 p0
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q6x_b2 E t1 p1
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := q6x_b3 E t2 p2
  obtain ⟨u, g4, p4, r4, m4, v4⟩ := q6x_b4 E t3 p3
  have g := (((g0.trans g1).trans g2).trans g3).trans g4
  have r : ∀ q, q ∉ [0] → u.r q = s.r q := fun q hq => by rw [r4, r3 q hq, r2 q hq, r1 q hq, r0]
  have m : u.mem = s.mem := by rw [m4, m3, m2, m1, m0]
  have k7 : lane 32 (u.v 7) 0 = 0 := by rw [v4, v3 7 (by decide), v2 7 (by decide), v1 7 (by decide), a0]
  have K : ∀ w : State, (∀ q ∈ [8, 9, 10], w.v q = u.v q) → K6 w := fun w h => by
    refine ⟨?_, ?_, ?_⟩
    · rw [h 8 (by decide), v4, v3 8 (by decide), v2 8 (by decide)]; exact a1
    · rw [h 9 (by decide), v4, v3 9 (by decide)]; exact a2
    · rw [h 10 (by decide), v4]; exact a3
  have p4 : u.pc = if u.r 6 = 0 then 0x177 else 0x95 := by rw [p4, r4]
  have done : ∀ w, Go (q6x E) u w → w.pc = 0x177 → Same [0, 1, 2, 6, 7, 10, 12] u w → lane 32 (w.v 7) 0 = dotk6 E E.htof (fun x y => E.mul32 y x) u.mem (u.r 7) (u.r 12) (u.r 10) (u.r 6).toNat →
      ∃ t, Go (q6x E) s t ∧ t.pc = 649 ∧ t.r 0 = wide (dotk6 E E.htof (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 1, 2, 6, 7, 10, 12] → t.r q = s.r q := fun w gw pw kw zw => by
    obtain ⟨z, gz, pz, xz, rz, mz⟩ := q6x_b5 E w pw
    refine ⟨z, (g.trans gw).trans gz, pz, by rw [xz, zw, m, r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)], by rw [mz, kw.mem, m], fun q hq => ?_⟩
    have := kw.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rz q (by simp [hq]), this, r q (by simp [hq])]
  by_cases h : u.r 6 = 0
  · refine done u (.refl u) (by rw [p4, ite_eq_left h]) (Same.refl _ u) ?_
    rw [k7, h]; rfl
  · obtain ⟨b, gb, pb, b2, rb, mb, vb, w5⟩ := q6x_a9 E u (by rw [p4, ite_eq_right h])
    obtain ⟨w, gw, pw, kw, zw⟩ := parts (part6_avx E) b pb b2 (by rw [rb 6 (by decide)]; exact h) (K b fun q hq => vb q (List.mem_cons_of_mem _ hq)) (by show lane 32 (b.v 5) 0 = _; rw [w5, mb, rb 7 (by decide)])
    refine done w (gb.trans gw) pw ⟨kw.mem.trans mb, fun q hq => ?_⟩ ?_
    · have := kw.r q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [this, rb q (by simp [hq])]
    · rw [zw, vb 7 (by decide), k7, mb, rb 7 (by decide), rb 12 (by decide), rb 10 (by decide), rb 6 (by decide)]; rfl

theorem q6x_without (E : Env) (s : State) (hp : s.pc = 0x183) : ∃ t, Go (q6x E) s t ∧ t.pc = 649 ∧ t.r 0 = wide (dotk6 E (soft E) (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧
    ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := by
  obtain ⟨u, g, p, r, m, k7, k8⟩ := q6x_e0 E s hp
  have p : u.pc = if u.r 6 = 0 then 0x285 else 0x199 := by rw [p, r 6 (by decide)]
  have done : ∀ w, Go (q6x E) u w → w.pc = 0x285 → Same [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] u w → lane 32 (w.v 7) 0 = dotk6 E (soft E) (fun x y => E.mul32 y x) u.mem (u.r 7) (u.r 12) (u.r 10) (u.r 6).toNat →
      ∃ t, Go (q6x E) s t ∧ t.pc = 649 ∧ t.r 0 = wide (dotk6 E (soft E) (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := fun w gw pw kw zw => by
    obtain ⟨z, gz, pz, xz, rz, mz⟩ := q6x_f6 E w pw
    refine ⟨z, (g.trans gw).trans gz, pz, by rw [xz, zw, m, r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)], by rw [mz, kw.mem, m], fun q hq => ?_⟩
    have := kw.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rz q (by simp [hq]), this, r q (by simp [hq])]
  by_cases h : u.r 6 = 0
  · refine done u (.refl u) (by rw [p, ite_eq_left h]) (Same.refl _ u) ?_
    rw [k7, h]; rfl
  · obtain ⟨b, gb, pb, b2, rb, mb, vb⟩ := q6x_e1 E u (by rw [p, ite_eq_right h])
    obtain ⟨w, gw, pw, kw, zw⟩ := parts (part6_plain E) b pb b2 (by rw [rb 6 (by decide)]; exact h) (by rw [vb]; exact k8) trivial
    refine done w (gb.trans gw) pw ⟨kw.mem.trans mb, fun q hq => ?_⟩ ?_
    · have := kw.r q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [this, rb q (by simp [hq])]
    · rw [zw, vb, k7, mb, rb 7 (by decide), rb 12 (by decide), rb 10 (by decide), rb 6 (by decide)]; rfl

/-- The loop of `dot` over blocks of Q6_K on x86-64, wherever it is run from: rdi holds where the first block is, r12 where the numbers of b are, r10 their scales, rsi how many blocks
there are. It comes to its end; rax is `dotk6` of them, whatever the operations on numbers with a point give and whatever `cpuid` answers: with AVX2 the instruction makes 32 bits
of 16 (`htof`), without it a multiplication does (`soft`). Of the memory only the 4 bytes at 0x7ffffc may have changed (none of the numbers lies there), of the registers those of the
list and the vectors. -/
theorem dot_q6k_x86 (E : Env) (s : State) (hp : s.pc = 0) (ha : ∀ i < 210 * (s.r 6).toNat, 4 ≤ (s.r 7 + BitVec.ofNat 64 i - 0x7ffffc).toNat) (hb : ∀ i < 256 * (s.r 6).toNat, 4 ≤ (s.r 12 + BitVec.ofNat 64 i - 0x7ffffc).toNat)
    (hsb : ∀ i < 32 * (s.r 6).toNat, 4 ≤ (s.r 10 + BitVec.ofNat 64 i - 0x7ffffc).toNat) :
    ∃ t cvt, (cvt = E.htof ∨ cvt = soft E) ∧ Go (q6x E) s t ∧ t.pc = 649 ∧ t.r 0 = wide (dotk6 E cvt (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧
      (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := by
  obtain ⟨t, g, c, _, mt, r⟩ := q6x_begins E s hp
  have same : ∀ cvt, dotk6 E cvt (fun x y => E.mul32 y x) t.mem (t.r 7) (t.r 12) (t.r 10) (t.r 6).toNat = dotk6 E cvt (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat := fun cvt => by
    rw [r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)]
    exact dotk6_congr E cvt _ (fun i hi => mt _ (ha i hi)) (fun i hi => mt _ (hb i hi)) fun i hi => mt _ (hsb i hi)
  rcases c with c | c
  · obtain ⟨w, gw, pw, xw, mw, rw'⟩ := q6x_with E t c
    refine ⟨w, E.htof, .inl rfl, g.trans gw, pw, by rw [xw, same], fun x hx => by rw [mw, mt x hx], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rw' q (by simp [hq]), r q (by simp [hq])]
  · obtain ⟨w, gw, pw, xw, mw, rw'⟩ := q6x_without E t c
    refine ⟨w, soft E, .inr rfl, g.trans gw, pw, by rw [xw, same], fun x hx => by rw [mw, mt x hx], fun q hq => ?_⟩
    have := rw' q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [this, r q (by simp [hq])]

end Ki.Vec
