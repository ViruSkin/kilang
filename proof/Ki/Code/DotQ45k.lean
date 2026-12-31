import Ki.Code.DotQ45kTab
/-! The loop of `dot` over blocks of Q4_K and Q5_K on x86-64: a part of 32 numbers, both ways from the beginning to the end (`dot_q45k_x86`). The way from part to part is that of Q2_K. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace Ki.Vec

theorem getLsbD15 (j : Nat) (hj : j < 8) : (15#8).getLsbD j = decide (j < 4) := by
  have : ∀ j < 8, (15#8).getLsbD j = decide (j < 4) := by decide
  exact this j hj
theorem getLsbD16 (j : Nat) (hj : j < 8) : (16#8).getLsbD j = decide (j = 4) := by
  have : ∀ j < 8, (16#8).getLsbD j = decide (j = 4) := by decide
  exact this j hj
theorem down15 (x : BitVec 256) (K : Nat) (hK : K ≤ 4) {i : Nat} (hi : i < 32) : lane 8 (mk 16 16 fun j => lane 16 x j >>> K) i &&& 15#8 = (lane 8 x i >>> K) &&& 15#8 := by
  rw [lane_8_16 (n := 16) _ hi (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, lane, hj, decide_true, Bool.true_and, getLsbD15 j hj]
  by_cases h4 : j < 4
  · have h1 : K + (8 * (i % 2) + j) < 16 := by omega
    have h2 : i / 2 * 16 + (K + (8 * (i % 2) + j)) = i * 8 + (K + j) := by omega
    have h3 : K + j < 8 := by omega
    simp only [h4, h1, h2, h3, decide_true, Bool.true_and, Bool.and_true]
  · simp only [h4, decide_false, Bool.and_false]
theorem fifth (x : BitVec 256) (z : BitVec 8) (K : Nat) (hK : K < 8) {i : Nat} (hi : i < 32) :
    lane 8 (mk 16 16 fun j => lane 16 (mk 16 16 fun j => lane 16 x j >>> K) j <<< 4) i &&& (z &&& 16#8) = ((lane 8 x i >>> K) <<< 4) &&& (z &&& 16#8) := by
  rw [lane_8_16 (n := 16) _ hi (by omega), lane_mk (by decide) _ (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, getLsbD16 j hj]
  by_cases h4 : j = 4
  · subst h4
    have a1 : 8 * (i % 2) + 4 < 16 := by omega
    have a2 : ¬ 8 * (i % 2) + 4 < 4 := by omega
    have a3 : K + (8 * (i % 2) + 4 - 4) < 16 := by omega
    have a4 : i / 2 * 16 + (K + (8 * (i % 2) + 4 - 4)) = i * 8 + (K + (4 - 4)) := by omega
    have a5 : K + (4 - 4) < 8 := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, lane, a1, a2, a3, a4, a5, show (4 : Nat) < 8 by decide, show ¬ (4 : Nat) < 4 by decide, decide_true, decide_false, Bool.true_and, Bool.not_false]
  · simp only [h4, decide_false, Bool.and_false]
theorem or16 : ∀ v : BitVec 8, v &&& 16#8 = 0#8 ∨ v &&& 16#8 = 16#8 := by decide +kernel
theorem low31 : ∀ n : BitVec 8, ((n &&& 15#8) ||| 16#8).toNat ≤ 31 ∧ ((n &&& 15#8) ||| 0#8).toNat ≤ 31 := by decide +kernel
theorem le31 (n g z : BitVec 8) : ((n &&& 15#8) ||| (g &&& (z &&& 16#8))).toNat ≤ 31 := by
  rw [← BitVec.and_assoc]
  rcases or16 (g &&& z) with e | e <;> rw [e]
  · exact (low31 n).2
  · exact (low31 n).1
theorem apart16 : ∀ n : BitVec 8, ((n &&& 15#8) ||| 16#8).setWidth 32 = (16#8).setWidth 32 + (n &&& 15#8).setWidth 32 ∧ ((n &&& 15#8) ||| 0#8).setWidth 32 = (0#8).setWidth 32 + (n &&& 15#8).setWidth 32 := by decide +kernel
/-- The two bits' worth of a number do not meet: or is and. -/
theorem apart (n g z : BitVec 8) : ((n &&& 15#8) ||| (g &&& (z &&& 16#8))).setWidth 32 = (g &&& (z &&& 16#8)).setWidth 32 + (n &&& 15#8).setWidth 32 := by
  rw [← BitVec.and_assoc]
  rcases or16 (g &&& z) with e | e <;> rw [e]
  · exact (apart16 n).2
  · exact (apart16 n).1

theorem at5 : ∀ j < 8, wide ((low (BitVec.ofNat 64 j) >>> 1) <<< 5) = BitVec.ofNat 64 (32 * (j / 2)) := by decide +kernel
theorem half4 : ∀ j < 8, (((low (BitVec.ofNat 64 j) &&& 1) <<< 2 : BitVec 32).setWidth 64).toNat = 4 * (j % 2) := by decide +kernel
theorem all8 : ∀ j < 8, ((low (BitVec.ofNat 64 j)).setWidth 64).toNat = j := by decide +kernel
theorem one16 : (1#16).signExtend 32 = 1#32 := by decide

def K5 (h : W) (s : State) : Prop := s.r 11 = h ∧ (∀ i < 32, lane 8 (s.v 8) i = 15#8) ∧ (∀ i < 32, lane 8 (s.v 9) i = 1#8) ∧ (∀ i < 16, lane 16 (s.v 10) i = 1#16) ∧ ∀ i < 32, lane 8 (s.v 11) i = (h >>> 1).setWidth 8 &&& 16#8
def D5 (E : Env) (m : W → BitVec 8) (a : W) (s : State) : Prop := lane 32 (s.v 5) 0 = E.htof (ld m a 2) ∧ lane 32 (s.v 6) 0 = E.htof (ld m (a + 2) 2)

theorem q5_at (a h : W) (j i : Nat) : a + (BitVec.ofNat 64 (32 * (j / 2)) + h) + 16 + BitVec.ofNat 64 i = a + h + BitVec.ofNat 64 (16 + 32 * (j / 2) + i) := by
  simp only [BitVec.ofNat_add]; rw [show (16 : W) = BitVec.ofNat 64 16 from rfl]; ac_rfl

theorem part5_avx (E : Env) (h : W) : Part (q5x E) E (k5val E E.htof (fun x y => E.mul32 y x) h) (h + 144) 0xc9 0x1d7 [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] (K5 h) (D5 E) := by
  intro s j hj hp h2 hK hD
  obtain ⟨kh, k8, k9, k10, k11⟩ := hK
  obtain ⟨d5, d6⟩ := hD
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := q5x_a1 E s hp
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q5x_a2 E t1 p1
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := q5x_a3 E t2 p2
  obtain ⟨t4, g4, p4, r4, m4, v4, a4, b4⟩ := q5x_a4 E t3 p3
  obtain ⟨t5, g5, p5, r5, m5, v5, a5, b5⟩ := q5x_a5 E t4 p4
  obtain ⟨t6, g6, p6, a6, r6, m6, v6⟩ := q5x_a6 E t5 p5
  have H : ∀ q ∈ [5, 6, 7, 8, 9, 10, 11], q ∈ [0, 5, 6, 7, 8, 9, 10, 11] := by decide
  have R2 : ∀ q, q ∉ [0] → t2.r q = s.r q := fun q hq => (r2 q hq).trans (r1 q hq)
  have R4 : ∀ q, q ∉ [0] → t4.r q = s.r q := fun q hq => by rw [r4, r3, R2 q hq]
  have R6 : ∀ q, q ∉ [0, 8, 9] → t6.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r6 q (by simp [hq]), r5, R4 q (by simp [hq])]
  have M2 := m2.trans m1; have M3 := m3.trans M2; have M6 := ((m6.trans m5).trans m4).trans M3
  have V2 : ∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t2.v q = s.v q := fun q hq => (v2 q hq).trans (v1 q hq)
  have V3 : ∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t3.v q = s.v q := fun q hq => (v3 q (H q hq)).trans (V2 q hq)
  have V6 : ∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t6.v q = s.v q := fun q hq => by rw [v6 q hq, v5 q hq, v4 q hq, V3 q hq]
  have Q : ∀ i < 32, lane 8 (mk 8 32 fun i => lane 8 (t3.v 0) i ||| lane 8 (t3.v 2) i) i = k5q h s.mem (s.r 7) j i := fun i hi => by
    rw [lane_mk (by decide) _ hi (by omega), v3 0 (by decide), a2 i hi, v1 8 (by decide), k8 i hi, r1 2 (by decide), h2, lane_64_32, half4 j hj, down15 _ _ (by omega) hi, a1 i hi, h2, at5 j hj, kh, q5_at,
      a3 i hi, V2 11 (by decide), k11 i hi, R2 2 (by decide), h2, lane_64_32, all8 j hj, fifth _ _ _ hj hi, lane_mk (by decide) _ hi (by omega), M2, R2 7 (by decide),
      show s.r 7 + 16 + BitVec.ofNat 64 i = s.r 7 + BitVec.ofNat 64 (16 + i) by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
    rfl
  have Y : ∀ i < 32, (lane 8 (mk 8 32 fun i => t3.mem (t3.r 12 + BitVec.ofNat 64 i)) i).signExtend 32 = w8 s.mem (s.r 12) i := fun i hi => by
    rw [lane_mk (by decide) _ hi (by omega), M3, r3, R2 12 (by decide)]; rfl
  have O : ∀ k < 16, (lane 16 (t4.v 10) k).signExtend 32 = (fun _ => 1#32) (k / 8) := fun k hk => by
    rw [v4 10 (by decide), V3 10 (by decide), k10 k hk]; exact one16
  have S1 := eight _ _ (t4.v 10) (fun t => (k5q h s.mem (s.r 7) j t).setWidth 32) (w8 s.mem (s.r 12)) (fun _ => 1#32) (fun i hi => by rw [Q i hi]; exact le31 _ _ _) (fun i hi => by rw [Q i hi]) Y O
  have S2 := eight (t3.v 9) (mk 8 32 fun i => t3.mem (t3.r 12 + BitVec.ofNat 64 i)) (t4.v 10) (fun _ => 1#32) (w8 s.mem (s.r 12)) (fun _ => 1#32) (fun i hi => by rw [V3 9 (by decide), k9 i hi]; decide)
    (fun i hi => by rw [V3 9 (by decide), k9 i hi]; rfl) Y O
  rw [a4, S1] at a5
  rw [b4, S2] at b5
  simp only [BitVec.one_mul] at a5 b5
  obtain ⟨t7, g7, p7, a7, b7, r7, m7, v7⟩ := q5x_d E t6 j hj ((R6 2 (by decide)).trans h2) p6
  obtain ⟨t8, g8, p8, r8, m8, v8, a8⟩ := q5x_t1 E t7 p7
  obtain ⟨t9, g9, p9, r9, m9, v9, a9⟩ := q5x_t2 E t8 p8
  obtain ⟨t10, g10, p10, c10, r10, m10, v10⟩ := q5x_a7 E t9 p9
  have R9 : ∀ q, q ∉ [0, 1, 3, 8, 9] → t9.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r9, r8, r7 q (by simp [hq]), R6 q (by simp [hq])]
  have M9 := ((m9.trans m8).trans m7).trans M6
  have M8 := (m8.trans m7).trans M6
  have V8 : ∀ q ∈ [5, 6, 7, 8, 9, 10, 11], t8.v q = s.v q := fun q hq => by rw [v8 q hq, v7, V6 q hq]
  have acc : lane 32 (t10.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (k5val E E.htof (fun x y => E.mul32 y x) h s.mem (s.r 7) (s.r 12) (s.r 10) j) := by
    rw [v10, a9, V8 7 (by decide), a8.1, a8.2, V8 5 (by decide), V8 6 (by decide), d5, d6, a7, b7, a6.1, a6.2, low_wide', low_wide', a5, b5, M6, R6 7 (by decide), M8, ← r9, R9 10 (by decide)]; rfl
  have KX : ∀ q ∈ [5, 6, 8, 9, 10, 11], t10.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v10, v9 q (by simp [hq]), V8 q (by simp; omega)]
  have MA := m10.trans M9
  have c2 : t10.r 2 = BitVec.ofNat 64 (j + 1) := by rw [c10.2.2, R9 2 (by decide), h2, at1 j hj]
  rw [low_wide', R9 2 (by decide), h2, at1 j hj] at p10
  simp only [at8 j hj] at p10
  have g := ((((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8).trans g9).trans g10
  have RX : ∀ q, q ∉ [0, 1, 2, 3, 8, 9, 10, 12] → t10.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r10 q (by simp [hq]), R9 q (by simp [hq])]
  have ka : ∀ u : State, u.r 11 = s.r 11 → (∀ q ∈ [8, 9, 10, 11], u.v q = s.v q) → K5 h u := fun u h0 h => by
    refine ⟨h0.trans kh, ?_, ?_, ?_, ?_⟩
    · rw [h 8 (by decide)]; exact k8
    · rw [h 9 (by decide)]; exact k9
    · rw [h 10 (by decide)]; exact k10
    · rw [h 11 (by decide)]; exact k11
  by_cases h8 : j + 1 = 8
  · rw [ite_eq_left h8] at p10
    obtain ⟨ta, ga, pa, ca, ra, ma, va⟩ := q5x_a8 E t10 p10
    have e6 : t10.r 6 = s.r 6 := RX 6 (by decide)
    have RA : ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] → ta.r q = s.r q := fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [ra q (by simp [hq]), RX q (by simp [hq])]
    by_cases h0 : s.r 6 - 1 = 0
    · refine ⟨ta, g.trans ga, ⟨ma.trans MA, RA⟩, ka _ (RA 11 (by decide)) fun q hq => ?_, ?_, ?_, by rw [va, acc], fun h => by omega, fun _ => ⟨by rw [ca.2, e6], fun _ => by rw [pa, e6, ite_eq_left h0], fun h => absurd h0 h⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [va, KX q (by simp; omega)]
      · rw [ra 12 (by decide), c10.1, R9 12 (by decide)]
      · rw [ra 10 (by decide), c10.2.1, R9 10 (by decide)]
    · obtain ⟨u, gu, pu, u2, ru, mu, vu, w5, w6⟩ := q5x_a9 E ta (by rw [pa, e6, ite_eq_right h0])
      refine ⟨u, (g.trans ga).trans gu, ⟨(mu.trans ma).trans MA, fun q hq => ?_⟩, ka _ ((ru 11 (by decide)).trans (RA 11 (by decide))) fun q hq => ?_, ?_, ?_, by rw [vu 7 (by decide), va, acc], fun h => by omega,
        fun _ => ⟨by rw [ru 6 (by decide), ca.2, e6], fun h => absurd h h0, fun _ => ⟨pu, u2, by rw [ru 7 (by decide), ca.1, RX 7 (by decide), RX 11 (by decide), kh, BitVec.add_assoc], by rw [w5, mu, ru 7 (by decide)], by rw [w6, mu, ru 7 (by decide)]⟩⟩⟩
      · have := RA q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        rw [ru q (by simp [hq]), this]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [vu q (by simp; omega), va, KX q (by simp; omega)]
      · rw [ru 12 (by decide), ra 12 (by decide), c10.1, R9 12 (by decide)]
      · rw [ru 10 (by decide), ra 10 (by decide), c10.2.1, R9 10 (by decide)]
  · rw [ite_eq_right h8] at p10
    refine ⟨t10, g, ⟨MA, fun q hq => RX q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])⟩, ka _ (RX 11 (by decide)) fun q hq => KX q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; simp; omega),
      by rw [c10.1, R9 12 (by decide)], by rw [c10.2.1, R9 10 (by decide)], acc, fun _ => ⟨p10, c2, RX 7 (by decide), RX 6 (by decide), ?_⟩, fun h => absurd h h8⟩
    exact ⟨by rw [KX 5 (by decide), MA, RX 7 (by decide), d5], by rw [KX 6 (by decide), MA, RX 7 (by decide), d6]⟩

/-! A part without AVX2: number by number. -/

theorem all8' : ∀ j < 8, (wide (low (BitVec.ofNat 64 j))).toNat % 32 = j := by decide +kernel
theorem half4' : ∀ j < 8, (wide ((low (BitVec.ofNat 64 j) &&& 1) <<< 2)).toNat % 32 = 4 * (j % 2) := by decide +kernel
theorem bits4 : ∀ K < 8, ∀ b : BitVec 8, (b.setWidth 32 >>> K &&& 15 : BitVec 32) = ((b >>> K) &&& 15#8).setWidth 32 := by decide +kernel
theorem bits5 : ∀ K : Nat, K < 8 → ∀ b : BitVec 8, ((b.setWidth 32 >>> K) <<< 4 &&& 16 : BitVec 32) = (((b >>> K) <<< 4) &&& 16#8).setWidth 32 := by decide +kernel
theorem hbit (y : BitVec 8) (h : W) : (y &&& 16#8).setWidth 32 &&& low h >>> 1 = (y &&& ((h >>> 1).setWidth 8 &&& 16#8)).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h8 : i < 8
  · have a1 : 1 + i < 32 := by omega
    have a2 : 1 + i < 64 := by omega
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, low, hi, h8, a1, decide_true, Bool.true_and]
    cases y.getLsbD i <;> cases (16#8).getLsbD i <;> simp
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge y i (by omega), Bool.false_and, Bool.and_false]

structure Num5 (h : W) (j : Nat) (s : State) (t : Nat) (u : State) : Prop where
  pc : u.pc = if t = 32 then 0x258 else 0x203
  same : Same [0, 1, 3, 8, 9] s u
  v : u.v = s.v
  cnt : u.r 3 = BitVec.ofNat 64 t
  a : low (u.r 8) = isum (fun t => (k5q h s.mem (s.r 7) j t).setWidth 32 * w8 s.mem (s.r 12) t) t
  b : low (u.r 9) = isum (w8 s.mem (s.r 12)) t

theorem nums5 (E : Env) (h : W) (j : Nat) (hj : j < 8) (s : State) (hp : s.pc = 0x203) (kh : s.r 11 = h) (h2 : s.r 2 = BitVec.ofNat 64 j) (h8 : s.r 8 = 0) (h9 : s.r 9 = 0) (h3 : s.r 3 = 0) :
    ∃ u, Go (q5x E) s u ∧ Num5 h j s 32 u := by
  refine loop (Num5 h j s) 32 ?_ 32 (Nat.le_refl _) s ⟨hp, Same.refl _ _, rfl, by rw [h3]; rfl, by rw [h8]; rfl, by rw [h9]; rfl⟩
  intro t u ht hu
  obtain ⟨u1, g1, p1, a1, r1, m1, v1⟩ := q5x_i1 E u (by rw [hu.pc, ite_eq_right (by omega)])
  obtain ⟨u2, g2, p2, a2, r2, m2, v2⟩ := q5x_i2 E u1 p1
  obtain ⟨u3, g3, p3, a3, r3, m3, v3⟩ := q5x_i3 E u2 p2
  obtain ⟨u4, g4, p4, a4, r4, m4, v4⟩ := q5x_i4 E u3 p3
  obtain ⟨u5, g5, p5, a5, r5, m5, v5⟩ := q5x_i5 E u4 p4
  obtain ⟨u6, g6, p6, a6, r6, m6, v6⟩ := q5x_i6 E u5 p5
  have o2 : u.r 2 = BitVec.ofNat 64 j := (hu.same.r 2 (by decide)).trans h2
  have o7 : u.r 7 = s.r 7 := hu.same.r 7 (by decide)
  have o11 : u.r 11 = h := (hu.same.r 11 (by decide)).trans kh
  have o12 : u.r 12 = s.r 12 := hu.same.r 12 (by decide)
  have R2 : ∀ q, q ∉ [0, 1, 8, 9] → u2.r q = u.r q := fun q hq => by
    have := r2 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [this, r1 q (by simp [hq])]
  have R4 : ∀ q, q ∉ [0, 1, 8, 9] → u4.r q = u.r q := fun q hq => by
    have := R2 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r4 q (by simp [hq]), r3 q (by simp [hq]), this]
  have M1 := m1.trans hu.same.mem; have M2 := m2.trans M1; have M4 := (m4.trans m3).trans M2
  have f : low (u1.r 0) = (((s.mem (s.r 7 + BitVec.ofNat 64 (16 + t)) >>> j) <<< 4) &&& ((h >>> 1).setWidth 8 &&& 16#8)).setWidth 32 := by
    have e : s.r 7 + BitVec.ofNat 64 t + 16 = s.r 7 + BitVec.ofNat 64 (16 + t) := by rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
    rw [a1, low_wide', o2, all8' j hj, low_byte8, bits5 j hj, o11, hbit, o7, hu.cnt, e, hu.same.mem]
  have n : low (u4.r 0) = ((s.mem (s.r 7 + h + BitVec.ofNat 64 (16 + 32 * (j / 2) + t)) >>> (4 * (j % 2))) &&& 15#8).setWidth 32 := by
    have e : s.r 7 + (BitVec.ofNat 64 (32 * (j / 2)) + h + BitVec.ofNat 64 t) + 16 = s.r 7 + h + BitVec.ofNat 64 (16 + 32 * (j / 2) + t) := by
      rw [← q5_at]; ac_rfl
    rw [a4, low_wide', r3 2 (by decide), R2 2 (by decide), o2, half4' j hj, a3, low_byte8, bits4 _ (by omega), R2 2 (by decide), o2, at5 j hj, R2 11 (by decide), o11, R2 3 (by decide), hu.cnt, R2 7 (by decide), o7, e, M2]
  have w1 : (u1.mem (u1.r 12 + u1.r 3)).signExtend 32 = w8 s.mem (s.r 12) t := by rw [M1, r1 12 (by decide), r1 3 (by decide), o12, hu.cnt]; rfl
  have w4 : (u4.mem (u4.r 12 + u4.r 3)).signExtend 32 = w8 s.mem (s.r 12) t := by rw [M4, R4 12 (by decide), R4 3 (by decide), o12, hu.cnt]; rfl
  have c3 : u6.r 3 = BitVec.ofNat 64 (t + 1) := by rw [a6, r5 3 (by decide), R4 3 (by decide), hu.cnt, inc32 t ht]
  refine ⟨u6, ((((g1.trans g2).trans g3).trans g4).trans g5).trans g6, ?_, ⟨(m6.trans m5).trans M4, fun q hq => ?_⟩, by rw [v6, v5, v4, v3, v2, v1, hu.v], c3, ?_, ?_⟩
  · rw [low_wide', ← a6, c3] at p6
    simp only [at32 t ht] at p6
    exact p6
  · have := hu.same.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r6 q (by simp [hq]), r5 q (by simp [hq]), R4 q (by simp [hq]), this]
  · rw [r6 8 (by decide), a5, low_wide', w4, n, r4 8 (by decide), r3 8 (by decide), a2.2, low_wide', w1, f, r1 8 (by decide), hu.a, BitVec.add_assoc, ← BitVec.add_mul]
    show _ = isum _ t + (k5q h s.mem (s.r 7) j t).setWidth 32 * _
    rw [k5q, apart]
  · rw [r6 9 (by decide), r5 9 (by decide), r4 9 (by decide), r3 9 (by decide), a2.1, low_wide', w1, r1 9 (by decide), hu.b]; rfl

theorem part5_plain (E : Env) (h : W) : Part (q5x E) E (k5val E (soft E) (fun x y => E.mul32 y x) h) (h + 144) 0x1fb 0x34a [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] (fun s => s.r 11 = h ∧ lane 32 (s.v 8) 0 = 0x77800000#32) (fun _ _ _ => True) := by
  intro s j hj hp h2 hK _
  obtain ⟨kh, k8⟩ := hK
  obtain ⟨t0, g0, p0, z0, r0, m0, v0⟩ := q5x_e2 E s hp
  obtain ⟨t1, g1, n1⟩ := nums5 E h j hj t0 p0 ((r0 11 (by decide)).trans kh) ((r0 2 (by decide)).trans h2) z0.1 z0.2.1 z0.2.2
  have R1 : ∀ q, q ∉ [0, 1, 3, 8, 9] → t1.r q = s.r q := fun q hq => by
    have := n1.same.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [this, r0 q (by simp [hq])]
  obtain ⟨tz, gz, pz, az, bz, rz, mz, vz⟩ := q5x_z E t1 j hj ((R1 2 (by decide)).trans h2) n1.pc
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q5x_f1 E tz pz
  have K2 : ∀ q ∈ [7, 8], t2.v q = s.v q := fun q hq => by rw [v2 q hq, vz, n1.v, v0]
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := q5x_g E t2 (by rw [K2 8 (by decide)]; exact k8) p2
  obtain ⟨t4, g4, p4, r4, m4, v4, a4⟩ := q5x_f2 E t3 p3
  have K4 : ∀ q ∈ [7, 8], t4.v q = s.v q := fun q hq => by rw [v4 q (List.mem_cons_of_mem _ hq), v3 q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)), K2 q hq]
  obtain ⟨t5, g5, p5, r5, m5, v5, a5⟩ := q5x_h E t4 (by rw [K4 8 (by decide)]; exact k8) p4
  obtain ⟨t6, g6, p6, r6, m6, v6, a6⟩ := q5x_f3 E t5 p5
  obtain ⟨t7, g7, p7, c7, r7, m7, v7⟩ := q5x_f4 E t6 p6
  have R0 : ∀ q, q ∉ [0, 1, 3, 8, 9] → t2.r q = s.r q := fun q hq => by
    have := R1 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r2, rz q (by simp [hq]), this]
  have R6 : ∀ q, q ∉ [0, 1, 3, 8, 9] → t6.r q = s.r q := fun q hq => by
    have := R0 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r6, r5 q (by simp [hq]), r4, r3 q (by simp [hq]), this]
  have M1 : t1.mem = s.mem := by rw [n1.same.mem, m0]
  have M2 : t2.mem = s.mem := by rw [m2, mz, M1]
  have M4 : t4.mem = s.mem := by rw [m4, m3, M2]
  have M7 : t7.mem = s.mem := by rw [m7, m6, m5, M4]
  have r47 : t4.r 7 = s.r 7 := by rw [r4, r3 7 (by decide), R0 7 (by decide)]
  have acc : lane 32 (t7.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (k5val E (soft E) (fun x y => E.mul32 y x) h s.mem (s.r 7) (s.r 12) (s.r 10) j) := by
    have r5' : t5.r 10 = s.r 10 := by rw [← R6 10 (by decide), r6]
    rw [v7, a6, v5 7 (by decide), K4 7 (by decide), v5 0 (by decide), a4, v3 0 (by decide), a2.1, a3, v5 1 (by decide), v4 1 (by decide), v3 1 (by decide), a2.2, a5, az, bz, n1.a, n1.b, r47, M4, M2, M1, m5, M4, r5',
      R0 7 (by decide), R1 7 (by decide), m0, r0 7 (by decide), r0 12 (by decide)]; rfl
  have K7 : lane 32 (t7.v 8) 0 = 0x77800000#32 := by rw [v7, v6 8 (by decide), v5 8 (by decide), K4 8 (by decide)]; exact k8
  have c2 : t7.r 2 = BitVec.ofNat 64 (j + 1) := by rw [c7.2.2, R6 2 (by decide), h2, at1 j hj]
  rw [low_wide', R6 2 (by decide), h2, at1 j hj] at p7
  simp only [at8 j hj] at p7
  have g := (((((((g0.trans g1).trans gz).trans g2).trans g3).trans g4).trans g5).trans g6).trans g7
  have R7 : ∀ q, q ∉ [0, 1, 2, 3, 8, 9, 10, 12] → t7.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7 q (by simp [hq]), R6 q (by simp [hq])]
  have r12 : t7.r 12 = s.r 12 + 32 := by rw [c7.1, R6 12 (by decide)]
  have r10 : t7.r 10 = s.r 10 + 4 := by rw [c7.2.1, R6 10 (by decide)]
  by_cases h8 : j + 1 = 8
  · rw [ite_eq_left h8] at p7
    obtain ⟨t9, g9, p9, c9, r9, m9, v9⟩ := q5x_f5 E t7 p7
    have e6 : t7.r 6 = s.r 6 := R7 6 (by decide)
    have R9 : ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] → t9.r q = s.r q := fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [r9 q (by simp [hq]), R7 q (by simp [hq])]
    by_cases h0 : s.r 6 - 1 = 0
    · exact ⟨t9, g.trans g9, ⟨m9.trans M7, R9⟩, ⟨(R9 11 (by decide)).trans kh, by rw [v9]; exact K7⟩, by rw [r9 12 (by decide), r12], by rw [r9 10 (by decide), r10], by rw [v9, acc], fun h => by omega,
        fun _ => ⟨by rw [c9.2, e6], fun _ => by rw [p9, e6, ite_eq_left h0], fun h => absurd h0 h⟩⟩
    · obtain ⟨u, gu, pu, u2, ru, mu, vu⟩ := q5x_e1 E t9 (by rw [p9, e6, ite_eq_right h0])
      refine ⟨u, (g.trans g9).trans gu, ⟨(mu.trans m9).trans M7, fun q hq => ?_⟩, ⟨((ru 11 (by decide)).trans (R9 11 (by decide))).trans kh, by rw [vu, v9]; exact K7⟩, by rw [ru 12 (by decide), r9 12 (by decide), r12], by rw [ru 10 (by decide), r9 10 (by decide), r10], by rw [vu, v9, acc],
        fun h => by omega, fun _ => ⟨by rw [ru 6 (by decide), c9.2, e6], fun h => absurd h h0, fun _ => ⟨pu, u2, by rw [ru 7 (by decide), c9.1, R7 7 (by decide), R7 11 (by decide), kh, BitVec.add_assoc], trivial⟩⟩⟩
      have := R9 q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [ru q (by simp [hq]), this]
  · rw [ite_eq_right h8] at p7
    exact ⟨t7, g, ⟨M7, fun q hq => R7 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])⟩, ⟨(R7 11 (by decide)).trans kh, K7⟩, r12, r10, acc, fun _ => ⟨p7, c2, R7 7 (by decide), R7 6 (by decide), trivial⟩, fun h => absurd h h8⟩

/-! Both ways, from the beginning to the end. -/

theorem q5x_with (E : Env) (s : State) (hp : s.pc = 0x5e) : ∃ t, Go (q5x E) s t ∧ t.pc = 846 ∧ t.r 0 = wide (dotk5 E E.htof (fun x y => E.mul32 y x) (s.r 11) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧
    ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] → t.r q = s.r q := by
  obtain ⟨t0, g0, p0, r0, m0, a0⟩ := q5x_b0 E s hp
  obtain ⟨t1, g1, p1, r1, m1, v1, a1⟩ := q5x_b1 E t0 p0
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q5x_b2 E t1 p1
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := q5x_b3 E t2 p2
  obtain ⟨t4, g4, p4, r4, m4, v4, a4⟩ := q5x_b4 E t3 p3
  obtain ⟨u, g5, p5, r5, m5, v5⟩ := q5x_b5 E t4 p4
  have g := ((((g0.trans g1).trans g2).trans g3).trans g4).trans g5
  have r : ∀ q, q ∉ [0, 1] → u.r q = s.r q := fun q hq => by
    have := r4 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r5, this, r3 q (by simp [hq]), r2 q (by simp [hq]), r1 q (by simp [hq]), r0]
  have m : u.mem = s.mem := by rw [m5, m4, m3, m2, m1, m0]
  have k7 : lane 32 (u.v 7) 0 = 0 := by rw [v5, v4 7 (by decide), v3 7 (by decide), v2 7 (by decide), v1 7 (by decide), a0]
  have K : ∀ w : State, w.r 11 = u.r 11 → (∀ q ∈ [8, 9, 10, 11], w.v q = u.v q) → K5 (u.r 11) w := fun w h0 h => by
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · rw [h 8 (by decide), v5, v4 8 (by decide), v3 8 (by decide), v2 8 (by decide)]; exact a1
    · rw [h 9 (by decide), v5, v4 9 (by decide), v3 9 (by decide)]; exact a2
    · rw [h 10 (by decide), v5, v4 10 (by decide)]; exact a3
    · rw [h 11 (by decide), v5, r5, r4 11 (by decide)]; exact a4
  have p4 : u.pc = if u.r 6 = 0 then 0x1d7 else 0xae := by rw [p5, r5]
  have done : ∀ w, Go (q5x E) u w → w.pc = 0x1d7 → Same [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] u w → lane 32 (w.v 7) 0 = dotk5 E E.htof (fun x y => E.mul32 y x) (u.r 11) u.mem (u.r 7) (u.r 12) (u.r 10) (u.r 6).toNat →
      ∃ t, Go (q5x E) s t ∧ t.pc = 846 ∧ t.r 0 = wide (dotk5 E E.htof (fun x y => E.mul32 y x) (s.r 11) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] → t.r q = s.r q := fun w gw pw kw zw => by
    obtain ⟨z, gz, pz, xz, rz, mz⟩ := q5x_b6 E w pw
    refine ⟨z, (g.trans gw).trans gz, pz, by rw [xz, zw, m, r 11 (by decide), r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)], by rw [mz, kw.mem, m], fun q hq => ?_⟩
    have := kw.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rz q (by simp [hq]), this, r q (by simp [hq])]
  by_cases h : u.r 6 = 0
  · refine done u (.refl u) (by rw [p4, ite_eq_left h]) (Same.refl _ u) ?_
    rw [k7, h]; rfl
  · obtain ⟨b, gb, pb, b2, rb, mb, vb, w5, w6⟩ := q5x_a9 E u (by rw [p4, ite_eq_right h])
    obtain ⟨w, gw, pw, kw, zw⟩ := parts (part5_avx E (u.r 11)) b pb b2 (by rw [rb 6 (by decide)]; exact h) (K b (rb 11 (by decide)) fun q hq => vb q (List.mem_cons_of_mem _ hq)) ⟨by rw [w5, mb, rb 7 (by decide)], by rw [w6, mb, rb 7 (by decide)]⟩
    refine done w (gb.trans gw) pw ⟨kw.mem.trans mb, fun q hq => ?_⟩ ?_
    · have := kw.r q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [this, rb q (by simp [hq])]
    · rw [zw, vb 7 (by decide), k7, mb, rb 7 (by decide), rb 12 (by decide), rb 10 (by decide), rb 6 (by decide)]; rfl

theorem q5x_without (E : Env) (s : State) (hp : s.pc = 0x1e3) : ∃ t, Go (q5x E) s t ∧ t.pc = 846 ∧ t.r 0 = wide (dotk5 E (soft E) (fun x y => E.mul32 y x) (s.r 11) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧
    ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] → t.r q = s.r q := by
  obtain ⟨u, g, p, r, m, k7, k8⟩ := q5x_e0 E s hp
  have p : u.pc = if u.r 6 = 0 then 0x34a else 0x1f9 := by rw [p, r 6 (by decide)]
  have done : ∀ w, Go (q5x E) u w → w.pc = 0x34a → Same [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] u w → lane 32 (w.v 7) 0 = dotk5 E (soft E) (fun x y => E.mul32 y x) (u.r 11) u.mem (u.r 7) (u.r 12) (u.r 10) (u.r 6).toNat →
      ∃ t, Go (q5x E) s t ∧ t.pc = 846 ∧ t.r 0 = wide (dotk5 E (soft E) (fun x y => E.mul32 y x) (s.r 11) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] → t.r q = s.r q := fun w gw pw kw zw => by
    obtain ⟨z, gz, pz, xz, rz, mz⟩ := q5x_f6 E w pw
    refine ⟨z, (g.trans gw).trans gz, pz, by rw [xz, zw, m, r 11 (by decide), r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)], by rw [mz, kw.mem, m], fun q hq => ?_⟩
    have := kw.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rz q (by simp [hq]), this, r q (by simp [hq])]
  by_cases h : u.r 6 = 0
  · refine done u (.refl u) (by rw [p, ite_eq_left h]) (Same.refl _ u) ?_
    rw [k7, h]; rfl
  · obtain ⟨b, gb, pb, b2, rb, mb, vb⟩ := q5x_e1 E u (by rw [p, ite_eq_right h])
    obtain ⟨w, gw, pw, kw, zw⟩ := parts (part5_plain E (u.r 11)) b pb b2 (by rw [rb 6 (by decide)]; exact h) ⟨rb 11 (by decide), by rw [vb]; exact k8⟩ trivial
    refine done w (gb.trans gw) pw ⟨kw.mem.trans mb, fun q hq => ?_⟩ ?_
    · have := kw.r q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [this, rb q (by simp [hq])]
    · rw [zw, vb, k7, mb, rb 7 (by decide), rb 12 (by decide), rb 10 (by decide), rb 6 (by decide)]; rfl

/-- The loop of `dot` over blocks of Q4_K and Q5_K on x86-64, wherever it is run from: r11 holds 0 for Q4_K, 32 for Q5_K, rdi where the first block is, r12 where the numbers of b are, r10 their scales, rsi how many blocks
there are. It comes to its end; rax is `dotk5` of them, whatever the operations on numbers with a point give and whatever `cpuid` answers: with AVX2 the instruction makes 32 bits
of 16 (`htof`), without it a multiplication does (`soft`). Of the memory only the 4 bytes at 0x7ffffc may have changed (none of the numbers lies there), of the registers those of the
list and the vectors. -/
theorem dot_q45k_x86 (E : Env) (s : State) (hp : s.pc = 0) (ha : ∀ i < ((s.r 11).toNat + 144) * (s.r 6).toNat, 4 ≤ (s.r 7 + BitVec.ofNat 64 i - 0x7ffffc).toNat) (hb : ∀ i < 256 * (s.r 6).toNat, 4 ≤ (s.r 12 + BitVec.ofNat 64 i - 0x7ffffc).toNat)
    (hsb : ∀ i < 32 * (s.r 6).toNat, 4 ≤ (s.r 10 + BitVec.ofNat 64 i - 0x7ffffc).toNat) :
    ∃ t cvt, (cvt = E.htof ∨ cvt = soft E) ∧ Go (q5x E) s t ∧ t.pc = 846 ∧ t.r 0 = wide (dotk5 E cvt (fun x y => E.mul32 y x) (s.r 11) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧
      (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] → t.r q = s.r q := by
  obtain ⟨t, g, c, _, mt, r⟩ := q5x_begins E s hp
  have same : ∀ cvt, dotk5 E cvt (fun x y => E.mul32 y x) (t.r 11) t.mem (t.r 7) (t.r 12) (t.r 10) (t.r 6).toNat = dotk5 E cvt (fun x y => E.mul32 y x) (s.r 11) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat := fun cvt => by
    rw [r 11 (by decide), r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)]
    exact dotk5_congr E cvt _ (fun i hi => mt _ (ha i hi)) (fun i hi => mt _ (hb i hi)) fun i hi => mt _ (hsb i hi)
  rcases c with c | c
  · obtain ⟨w, gw, pw, xw, mw, rw'⟩ := q5x_with E t c
    refine ⟨w, E.htof, .inl rfl, g.trans gw, pw, by rw [xw, same], fun x hx => by rw [mw, mt x hx], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rw' q (by simp [hq]), r q (by simp [hq])]
  · obtain ⟨w, gw, pw, xw, mw, rw'⟩ := q5x_without E t c
    refine ⟨w, soft E, .inr rfl, g.trans gw, pw, by rw [xw, same], fun x hx => by rw [mw, mt x hx], fun q hq => ?_⟩
    have := rw' q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [this, r q (by simp [hq])]

end Ki.Vec
