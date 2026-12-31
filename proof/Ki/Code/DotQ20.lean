import Ki.Code.DotQ20Tab
/-! The loop of `dot` over blocks of Q2_0 (type 42, 18 bytes for 64 numbers of 2 bits) on x86-64: a part of 32 numbers, both ways from the beginning to the end (`dot_q20_x86`).
A block has 2 parts here; the rest is as in `DotQ1.lean`. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace Ki.Vec

/-- One part: from its begin to the next, or to the next block, or to the end. -/
def Part2 (c : Code) (E : Env) (V : (W → BitVec 8) → W → W → W → Nat → BitVec 32) (Z : W) (bd ex : Nat) (lst : List Nat) (K : State → Prop) (D : (W → BitVec 8) → W → State → Prop) : Prop :=
  ∀ s j, j < 2 → s.pc = bd → s.r 2 = BitVec.ofNat 64 j → K s → D s.mem (s.r 7) s → ∃ t, Go c s t ∧ Same lst s t ∧ K t ∧ t.r 12 = s.r 12 + 32 ∧ t.r 10 = s.r 10 + 4 ∧
    lane 32 (t.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (V s.mem (s.r 7) (s.r 12) (s.r 10) j) ∧
    (j + 1 < 2 → t.pc = bd ∧ t.r 2 = BitVec.ofNat 64 (j + 1) ∧ t.r 7 = s.r 7 ∧ t.r 6 = s.r 6 ∧ D t.mem (t.r 7) t) ∧
    (j + 1 = 2 → t.r 6 = s.r 6 - 1 ∧ (s.r 6 - 1 = 0 → t.pc = ex) ∧ (s.r 6 - 1 ≠ 0 → t.pc = bd ∧ t.r 2 = 0 ∧ t.r 7 = s.r 7 + Z ∧ D t.mem (t.r 7) t))

structure Parts2 (E : Env) (V : (W → BitVec 8) → W → W → W → Nat → BitVec 32) (Z : W) (bd ex : Nat) (lst : List Nat) (K : State → Prop) (D : (W → BitVec 8) → W → State → Prop) (s : State) (k : Nat) (u : State) : Prop where
  same : Same lst s u
  keep : K u
  p12 : u.r 12 = s.r 12 + BitVec.ofNat 64 k * 32
  p10 : u.r 10 = s.r 10 + BitVec.ofNat 64 k * 4
  acc : lane 32 (u.v 7) 0 = blocks E.add32 (lane 32 (s.v 7) 0)
    (fun k => V s.mem (s.r 7 + BitVec.ofNat 64 (k / 2) * Z) (s.r 12 + BitVec.ofNat 64 k * 32) (s.r 10 + BitVec.ofNat 64 k * 4) (k % 2)) k
  cnt : u.r 6 = BitVec.ofNat 64 ((s.r 6).toNat - k / 2)
  more : k < 2 * (s.r 6).toNat → u.pc = bd ∧ u.r 2 = BitVec.ofNat 64 (k % 2) ∧ u.r 7 = s.r 7 + BitVec.ofNat 64 (k / 2) * Z ∧ D u.mem (u.r 7) u
  last : k = 2 * (s.r 6).toNat → u.pc = ex

/-- All the parts of all the blocks. -/
theorem parts2 {c : Code} {E : Env} {V : (W → BitVec 8) → W → W → W → Nat → BitVec 32} {Z : W} {bd ex : Nat} {lst : List Nat} {K : State → Prop} {D : (W → BitVec 8) → W → State → Prop} (h : Part2 c E V Z bd ex lst K D)
    (s : State) (hp : s.pc = bd) (h2 : s.r 2 = 0) (h6 : s.r 6 ≠ 0) (hK : K s) (hD : D s.mem (s.r 7) s) :
    ∃ t, Go c s t ∧ t.pc = ex ∧ Same lst s t ∧ lane 32 (t.v 7) 0 = blocks E.add32 (lane 32 (s.v 7) 0)
      (fun k => V s.mem (s.r 7 + BitVec.ofNat 64 (k / 2) * Z) (s.r 12 + BitVec.ofNat 64 k * 32) (s.r 10 + BitVec.ofNat 64 k * 4) (k % 2)) (2 * (s.r 6).toNat) := by
  have hn := (s.r 6).isLt
  have pos : 0 < (s.r 6).toNat := by
    rcases Nat.eq_zero_or_pos (s.r 6).toNat with e | e
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [e]; rfl)) h6
    · exact e
  obtain ⟨t, g, ht⟩ := loop (Parts2 E V Z bd ex lst K D s) (2 * (s.r 6).toNat) (by
    intro k u hk hu
    obtain ⟨a1, a2, a3, a4⟩ := hu.more hk
    obtain ⟨t, g, b1, b2, b3, b4, b5, b6, b7⟩ := h u (k % 2) (Nat.mod_lt _ (by decide)) a1 a2 hu.keep a4
    have acc : lane 32 (t.v 7) 0 = blocks E.add32 (lane 32 (s.v 7) 0) (fun k => V s.mem (s.r 7 + BitVec.ofNat 64 (k / 2) * Z) (s.r 12 + BitVec.ofNat 64 k * 32)
        (s.r 10 + BitVec.ofNat 64 k * 4) (k % 2)) (k + 1) := by
      rw [b5, hu.acc, hu.same.mem, a3, hu.p12, hu.p10]; rfl
    have p12 : t.r 12 = s.r 12 + BitVec.ofNat 64 (k + 1) * 32 := by rw [b3, hu.p12, next]
    have p10 : t.r 10 = s.r 10 + BitVec.ofNat 64 (k + 1) * 4 := by rw [b4, hu.p10, next]
    by_cases hj : k % 2 + 1 < 2
    · obtain ⟨c1, c2, c3, c4, c5⟩ := b6 hj
      have e1 : (k + 1) / 2 = k / 2 := by omega
      have e2 : (k + 1) % 2 = k % 2 + 1 := by omega
      exact ⟨t, g, hu.same.trans b1, b2, p12, p10, acc, by rw [c4, hu.cnt, e1], fun _ => ⟨c1, by rw [c2, e2], by rw [c3, a3, e1], c5⟩, fun e => by omega⟩
    · obtain ⟨c1, c2, c3⟩ := b7 (by omega)
      have e1 : (k + 1) / 2 = k / 2 + 1 := by omega
      have e2 : (k + 1) % 2 = 0 := by omega
      have e3 : u.r 6 - 1 = BitVec.ofNat 64 ((s.r 6).toNat - (k / 2 + 1)) := by rw [hu.cnt]; bv_omega
      refine ⟨t, g, hu.same.trans b1, b2, p12, p10, acc, by rw [c1, e3, e1], fun hm => ?_, fun e => c2 ?_⟩
      · obtain ⟨d1, d2, d3, d4⟩ := c3 (by rw [e3]; intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; have z : (0 : W).toNat = 0 := rfl; omega)
        exact ⟨d1, by rw [d2, e2]; rfl, by rw [d3, a3, e1, next], d4⟩
      · rw [e3, show (s.r 6).toNat - (k / 2 + 1) = 0 by omega]; rfl) (2 * (s.r 6).toNat) (Nat.le_refl _) s
    ⟨Same.refl _ _, hK, by simp, by simp, rfl, by simp, fun _ => ⟨hp, by rw [h2]; rfl, by simp, hD⟩, fun e => by omega⟩
  exact ⟨t, g, ht.last rfl, ht.same, ht.acc⟩

/-- Or, byte by byte, is or of each 32 bits. -/
theorem lane_or32 (a b : BitVec 256) {i : Nat} (hi : i < 8) : lane 32 (mk 8 32 fun i => lane 8 a i ||| lane 8 b i) i = lane 32 a i ||| lane 32 b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : i * 32 + j < 32 * 8 := by omega
  have h2 : i * 32 + j < 256 := by omega
  have h3 : (i * 32 + j) / 8 * 8 + (i * 32 + j) % 8 = i * 32 + j := by omega
  have h4 : (i * 32 + j) % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hj, decide_true, Bool.true_and, getLsbD_mk 8 (by decide), h1, h2, h3, h4]
theorem lane_8_of_32 (v : BitVec 256) {i : Nat} (hi : i < 32) : lane 8 v i = (lane 32 v (i / 4)).extractLsb' (8 * (i % 4)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : 8 * (i % 4) + j < 32 := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', hj, h1, decide_true, Bool.true_and]
  congr 1; omega
theorem four2 : ∀ x : BitVec 8, ∀ k < 4, ((x.setWidth 32 ||| x.setWidth 32 <<< 6) ||| (x.setWidth 32 ||| x.setWidth 32 <<< 6) <<< 12).extractLsb' (8 * k) 8 &&& 3#8 = (x >>> (2 * k)) &&& 3#8 := by decide +kernel
/-- Byte i of the spread bytes: number i % 4 of byte i / 4 is lowest in it. -/
theorem spread2_lane (z : Nat → BitVec 8) {i : Nat} (hi : i < 32) : lane 8 (spread2 z) i &&& 3#8 = (z (i / 4) >>> (2 * (i % 4))) &&& 3#8 := by
  have hk : i / 4 < 8 := by omega
  have e : lane 32 (spread2 z) (i / 4) = ((z (i / 4)).setWidth 32 ||| (z (i / 4)).setWidth 32 <<< 6) ||| ((z (i / 4)).setWidth 32 ||| (z (i / 4)).setWidth 32 <<< 6) <<< 12 := by
    unfold spread2
    simp only [lane_or32 _ _ hk, lane_mk (w := 32) (by decide) _ hk (by omega)]
  rw [lane_8_of_32 _ hi, e]
  exact four2 _ _ (Nat.mod_lt _ (by decide))
theorem q20_le : ∀ x : BitVec 8, (x &&& 3#8).toNat ≤ 63 := by decide +kernel
theorem at2b : ∀ j < 2, (BitVec.ofNat 64 (j + 1) = 2#64) = (j + 1 = 2) := fun j hj => by
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> simp
theorem tim8 : ∀ j < 2, BitVec.ofNat 64 j * 8 = BitVec.ofNat 64 (8 * j) := by decide +kernel
theorem q20_at (a : W) (j : Nat) (hj : j < 2) (i : Nat) : a + BitVec.ofNat 64 j * 8 + 2 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (2 + (8 * j + i)) := by
  rw [tim8 j hj]; simp only [BitVec.ofNat_add]; rw [show (2 : W) = BitVec.ofNat 64 2 from rfl]; ac_rfl

def K20 (s : State) : Prop := ((∀ i < 32, lane 8 (s.v 9) i = 1#8) ∧ ∀ i < 16, lane 16 (s.v 9) i = 257#16) ∧ ∀ i < 32, lane 8 (s.v 10) i = 3#8
def D20 (E : Env) (m : W → BitVec 8) (a : W) (s : State) : Prop := lane 32 (s.v 5) 0 = E.htof (ld m a 2)

theorem part20_avx (E : Env) : Part2 (q20x E) E (k20val E E.htof fun x y => E.mul32 y x) 18 0x95 0x111 [0, 1, 2, 6, 7, 10, 12] K20 (D20 E) := by
  intro s j hj hp h2 hK hD
  obtain ⟨⟨k9, k9'⟩, k10⟩ := hK
  have d5 : lane 32 (s.v 5) 0 = E.htof (ld s.mem (s.r 7) 2) := hD
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q20x_a1 E s hp
  obtain ⟨t4, g4, p4, r4, m4, v4, a4⟩ := q20x_a3 E t2 p2
  obtain ⟨t5, g5, p5, r5, m5, v5, a5⟩ := q20x_a4 E t4 p4
  obtain ⟨t6, g6, p6, r6, m6, v6, a6⟩ := q20x_a5 E t5 p5
  obtain ⟨t7, g7, p7, r7, m7, v7, a7⟩ := q20x_a6 E t6 p6
  obtain ⟨t8, g8, p8, c8, r8, m8, v8⟩ := q20x_a8 E t7 p7
  have R2 : t2.r = s.r := r2
  have R7 : ∀ q, q ∉ [0, 1] → t7.r q = s.r q := fun q _ => by rw [r7, r6, r5, r4, R2]
  have M2 := m2; have M6 := ((m6.trans m5).trans m4).trans M2; have M7 := m7.trans M6
  have V2 : ∀ q ∈ [5, 7, 9, 10], t2.v q = s.v q := v2
  have V4 : ∀ q ∈ [5, 7, 9, 10], t4.v q = s.v q := fun q hq => (v4 q hq).trans (V2 q hq)
  have V6 : ∀ q ∈ [5, 7, 9, 10], t6.v q = s.v q := fun q hq => by rw [v6 q hq, v5 q hq, V4 q hq]
  have Q : ∀ i < 32, lane 8 (t2.v 0) i = k20q s.mem (s.r 7) j i := fun i hi => by
    rw [a2, lane_mk (by decide) _ hi (by omega), k10 i hi, spread2_lane _ hi, h2, q20_at _ j hj]; rfl
  have Y : ∀ i < 32, (lane 8 (mk 8 32 fun i => t2.mem (t2.r 12 + BitVec.ofNat 64 i)) i).signExtend 32 = w8 s.mem (s.r 12) i := fun i hi => by
    rw [lane_mk (by decide) _ hi (by omega), M2, R2]; rfl
  have S1 := eight1 _ (t2.v 9) _ (mk 16 16 fun i => lane 16 (t4.v 9) i >>> 8) (fun t => (k20q s.mem (s.r 7) j t).setWidth 32) (w8 s.mem (s.r 12)) (fun _ => 1#32)
    (fun i hi => by rw [Q i hi]; exact q20_le _) (fun i hi => by rw [V2 9 (by decide), k9 i hi]) (fun i hi => by rw [Q i hi]) Y (fun k hk => by
      rw [lane_mk (by decide) _ hk (by omega), V4 9 (by decide), k9' k hk, one257]) _ a4
  rw [a5, S1] at a6
  simp only [BitVec.one_mul] at a6
  have acc : lane 32 (t8.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (k20val E E.htof (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) j) := by
    rw [v8, a7, V6 7 (by decide), V6 5 (by decide), d5, a6, M6, ← r7, R7 10 (by decide)]; rfl
  have K8 : ∀ q ∈ [5, 9, 10], t8.v q = s.v q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [v8, v7 q (by simp [hq]), V6 q (by simp; omega)]
  have M8 := m8.trans M7
  have c2 : t8.r 2 = BitVec.ofNat 64 (j + 1) := by rw [c8.2.2, R7 2 (by decide), h2, at1 j (by omega)]
  rw [low_wide', R7 2 (by decide), h2, at1 j (by omega)] at p8
  simp only [at2b j hj] at p8
  have g := ((((g2.trans g4).trans g5).trans g6).trans g7).trans g8
  have R8 : ∀ q, q ∉ [0, 1, 2, 10, 12] → t8.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r8 q (by simp [hq]), R7 q (by simp [hq])]
  have ka : ∀ u : State, (∀ q ∈ [9, 10], u.v q = s.v q) → K20 u := fun u h => by
    refine ⟨?_, ?_⟩
    · rw [h 9 (by decide)]; exact ⟨k9, k9'⟩
    · rw [h 10 (by decide)]; exact k10
  by_cases h8 : j + 1 = 2
  · rw [ite_eq_left h8] at p8
    obtain ⟨t9, g9, p9, c9, r9, m9, v9⟩ := q20x_aA E t8 p8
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
    · obtain ⟨u, gu, pu, u2, ru, mu, vu, w5⟩ := q20x_a9 E t9 (by rw [p9, e6, ite_eq_right h0])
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

theorem and3 : ∀ t < 32, (wide ((low (BitVec.ofNat 64 t) &&& 3) + (low (BitVec.ofNat 64 t) &&& 3))).toNat % 32 = 2 * (t % 4) := by decide +kernel
theorem sh2 : ∀ t < 32, wide (low (BitVec.ofNat 64 t) >>> 2) = BitVec.ofNat 64 (t / 4) := by decide +kernel
theorem two3 (k : Nat) (h : k < 4) (b : BitVec 8) : (b.setWidth 32 >>> (2 * k) &&& 3 : BitVec 32) = ((b >>> (2 * k)) &&& 3#8).setWidth 32 := by
  have : ∀ k : Nat, k < 4 → ∀ b : BitVec 8, (b.setWidth 32 >>> (2 * k) &&& 3 : BitVec 32) = ((b >>> (2 * k)) &&& 3#8).setWidth 32 := by decide +kernel
  exact this k h b

structure Num20 (j : Nat) (s : State) (t : Nat) (u : State) : Prop where
  pc : u.pc = if t = 32 then 0x16e else 0x13b
  same : Same [0, 1, 8, 11] s u
  v : u.v = s.v
  cnt : u.r 11 = BitVec.ofNat 64 t
  a : low (u.r 8) = isum (fun t => ((k20q s.mem (s.r 7) j t).setWidth 32 - 1#32) * w8 s.mem (s.r 12) t) t

theorem nums20 (E : Env) (j : Nat) (hj : j < 2) (s : State) (hp : s.pc = 0x13b) (h2 : s.r 2 = BitVec.ofNat 64 j) (h8 : s.r 8 = 0) (h11 : s.r 11 = 0) : ∃ u, Go (q20x E) s u ∧ Num20 j s 32 u := by
  refine loop (Num20 j s) 32 ?_ 32 (Nat.le_refl _) s ⟨hp, Same.refl _ _, rfl, by rw [h11]; rfl, by rw [h8]; rfl⟩
  intro t u ht hu
  obtain ⟨u1, g1, p1, a1, r1, m1, v1⟩ := q20x_i1 E u (by rw [hu.pc, ite_eq_right (by omega)])
  obtain ⟨u2, g2, p2, a2, r2, m2, v2⟩ := q20x_i2 E u1 p1
  obtain ⟨u3, g3, p3, a3, r3, m3, v3⟩ := q20x_i3 E u2 p2
  obtain ⟨u4, g4, p4, a4, r4, m4, v4⟩ := q20x_i4 E u3 p3
  obtain ⟨u5, g5, p5, a5, r5, m5, v5⟩ := q20x_i5 E u4 p4
  have o2 : u.r 2 = BitVec.ofNat 64 j := (hu.same.r 2 (by decide)).trans h2
  have o7 : u.r 7 = s.r 7 := hu.same.r 7 (by decide)
  have o12 : u.r 12 = s.r 12 := hu.same.r 12 (by decide)
  have R2 : ∀ q, q ∉ [0, 1] → u2.r q = u.r q := fun q hq => (r2 q hq).trans (r1 q hq)
  have R3 : ∀ q, q ∉ [0, 1] → u3.r q = u.r q := fun q hq => (r3 q hq).trans (R2 q hq)
  have M1 := m1.trans hu.same.mem; have M2 := m2.trans M1; have M4 := (m4.trans m3).trans M2
  have w : low (u2.r 0) = (k20q s.mem (s.r 7) j t).setWidth 32 - 1#32 := by
    have e : s.r 7 + (BitVec.ofNat 64 (t / 4) + BitVec.ofNat 64 j * 8) + 2 = s.r 7 + BitVec.ofNat 64 (2 + (8 * j + t / 4)) := by rw [← q20_at _ j hj]; ac_rfl
    rw [a2, low_wide', r1 11 (by decide), hu.cnt, and3 t ht, a1, low_byte8, hu.cnt, sh2 t ht, o2, o7, e, hu.same.mem, two3 _ (Nat.mod_lt _ (by decide))]; rfl
  have b : (u2.mem (u2.r 12 + u2.r 11)).signExtend 32 = w8 s.mem (s.r 12) t := by rw [M2, R2 12 (by decide), R2 11 (by decide), o12, hu.cnt]; rfl
  have c11 : u5.r 11 = BitVec.ofNat 64 (t + 1) := by rw [a5, r4 11 (by decide), R3 11 (by decide), hu.cnt, inc32 t ht]
  refine ⟨u5, (((g1.trans g2).trans g3).trans g4).trans g5, ?_, ⟨m5.trans M4, fun q hq => ?_⟩, by rw [v5, v4, v3, v2, v1, hu.v], c11, ?_⟩
  · rw [low_wide', ← a5, c11] at p5
    simp only [at32 t ht] at p5
    exact p5
  · have := hu.same.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r5 q (by simp [hq]), r4 q (by simp [hq]), R3 q (by simp [hq]), this]
  · rw [r5 8 (by decide), a4, low_wide', a3, low_wide', b, w, R3 8 (by decide), hu.a]; rfl

theorem part20_plain (E : Env) : Part2 (q20x E) E (k20val E (soft E) fun x y => E.mul32 y x) 18 0x135 0x1d3 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] (fun s => lane 32 (s.v 8) 0 = 0x77800000#32) (fun _ _ _ => True) := by
  intro s j hj hp h2 k8 _
  obtain ⟨t0, g0, p0, z0, r0, m0, v0⟩ := q20x_e2 E s hp
  obtain ⟨t1, g1, n1⟩ := nums20 E j hj t0 p0 ((r0 2 (by decide)).trans h2) z0.1 z0.2
  obtain ⟨t2, g2, p2, r2, m2, v2, a2⟩ := q20x_f1 E t1 n1.pc
  have K2 : ∀ q ∈ [7, 8], t2.v q = s.v q := fun q hq => by rw [v2 q hq, n1.v, v0]
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := q20x_g E t2 (by rw [K2 8 (by decide)]; exact k8) p2
  obtain ⟨t6, g6, p6, r6, m6, v6, a6⟩ := q20x_f2 E t3 p3
  obtain ⟨t7, g7, p7, c7, r7, m7, v7⟩ := q20x_f4 E t6 p6
  have R0 : ∀ q, q ∉ [0, 1, 3, 8, 11] → t2.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r2, n1.same.r q (by simp [hq]), r0 q (by simp [hq])]
  have R6 : ∀ q, q ∉ [0, 1, 3, 8, 11] → t6.r q = s.r q := fun q hq => by
    have := R0 q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r6, r3 q (by simp [hq]), this]
  have M2 : t2.mem = s.mem := by rw [m2, n1.same.mem, m0]
  have M7 : t7.mem = s.mem := by rw [m7, m6, m3, M2]
  have acc : lane 32 (t7.v 7) 0 = E.add32 (lane 32 (s.v 7) 0) (k20val E (soft E) (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) j) := by
    rw [v7, a6, v3 7 (by decide), K2 7 (by decide), v3 0 (by decide), a2, a3, n1.a, m3, M2, ← r6, R6 10 (by decide), R0 7 (by decide), m0, r0 7 (by decide), r0 12 (by decide)]; rfl
  have K7 : lane 32 (t7.v 8) 0 = 0x77800000#32 := by rw [v7, v6 8 (by decide), v3 8 (by decide), K2 8 (by decide)]; exact k8
  have c2 : t7.r 2 = BitVec.ofNat 64 (j + 1) := by rw [c7.2.2, R6 2 (by decide), h2, at1 j (by omega)]
  rw [low_wide', R6 2 (by decide), h2, at1 j (by omega)] at p7
  simp only [at2b j hj] at p7
  have g := ((((g0.trans g1).trans g2).trans g3).trans g6).trans g7
  have R7 : ∀ q, q ∉ [0, 1, 2, 3, 8, 9, 10, 11, 12] → t7.r q = s.r q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [r7 q (by simp [hq]), R6 q (by simp [hq])]
  have r12 : t7.r 12 = s.r 12 + 32 := by rw [c7.1, R6 12 (by decide)]
  have r10 : t7.r 10 = s.r 10 + 4 := by rw [c7.2.1, R6 10 (by decide)]
  by_cases h8 : j + 1 = 2
  · rw [ite_eq_left h8] at p7
    obtain ⟨t9, g9, p9, c9, r9, m9, v9⟩ := q20x_f5 E t7 p7
    have e6 : t7.r 6 = s.r 6 := R7 6 (by decide)
    have R9 : ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t9.r q = s.r q := fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [r9 q (by simp [hq]), R7 q (by simp [hq])]
    by_cases h0 : s.r 6 - 1 = 0
    · exact ⟨t9, g.trans g9, ⟨m9.trans M7, R9⟩, by show lane 32 (t9.v 8) 0 = _; rw [v9]; exact K7, by rw [r9 12 (by decide), r12], by rw [r9 10 (by decide), r10], by rw [v9, acc], fun h => by omega,
        fun _ => ⟨by rw [c9.2, e6], fun _ => by rw [p9, e6, ite_eq_left h0], fun h => absurd h0 h⟩⟩
    · obtain ⟨u, gu, pu, u2, ru, mu, vu⟩ := q20x_e1 E t9 (by rw [p9, e6, ite_eq_right h0])
      refine ⟨u, (g.trans g9).trans gu, ⟨(mu.trans m9).trans M7, fun q hq => ?_⟩, by show lane 32 (u.v 8) 0 = _; rw [vu, v9]; exact K7, by rw [ru 12 (by decide), r9 12 (by decide), r12], by rw [ru 10 (by decide), r9 10 (by decide), r10], by rw [vu, v9, acc],
        fun h => by omega, fun _ => ⟨by rw [ru 6 (by decide), c9.2, e6], fun h => absurd h h0, fun _ => ⟨pu, u2, by rw [ru 7 (by decide), c9.1, R7 7 (by decide)], trivial⟩⟩⟩
      have := R9 q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [ru q (by simp [hq]), this]
  · rw [ite_eq_right h8] at p7
    exact ⟨t7, g, ⟨M7, fun q hq => R7 q (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq; simp [hq])⟩, K7, r12, r10, acc, fun _ => ⟨p7, c2, R7 7 (by decide), R7 6 (by decide), trivial⟩, fun h => absurd h h8⟩

/-! Both ways, from the beginning to the end. -/

theorem q20x_with (E : Env) (s : State) (hp : s.pc = 0x5e) : ∃ t, Go (q20x E) s t ∧ t.pc = 471 ∧ t.r 0 = wide (dotk20 E E.htof (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧
    ∀ q, q ∉ [0, 1, 2, 6, 7, 10, 12] → t.r q = s.r q := by
  obtain ⟨t0, g0, p0, r0, m0, a0⟩ := q20x_b0 E s hp
  obtain ⟨t2, g2, p2, r2, m2, v2, a2, a2'⟩ := q20x_b2 E t0 p0
  obtain ⟨t3, g3, p3, r3, m3, v3, a3⟩ := q20x_b3 E t2 p2
  obtain ⟨u, g4, p4, r4, m4, v4⟩ := q20x_b4 E t3 p3
  have g := ((g0.trans g2).trans g3).trans g4
  have r : ∀ q, q ∉ [0] → u.r q = s.r q := fun q hq => by rw [r4, r3 q hq, r2 q hq, r0]
  have m : u.mem = s.mem := by rw [m4, m3, m2, m0]
  have k7 : lane 32 (u.v 7) 0 = 0 := by rw [v4, v3 7 (by decide), v2 7 (by decide), a0]
  have K : ∀ w : State, (∀ q ∈ [9, 10], w.v q = u.v q) → K20 w := fun w h => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h 9 (by decide), v4, v3 9 (by decide)]; exact a2
    · rw [h 9 (by decide), v4, v3 9 (by decide)]; exact a2'
    · rw [h 10 (by decide), v4]; exact a3
  have p4 : u.pc = if u.r 6 = 0 then 0x111 else 0x87 := by rw [p4, r4]
  have done : ∀ w, Go (q20x E) u w → w.pc = 0x111 → Same [0, 1, 2, 6, 7, 10, 12] u w → lane 32 (w.v 7) 0 = dotk20 E E.htof (fun x y => E.mul32 y x) u.mem (u.r 7) (u.r 12) (u.r 10) (u.r 6).toNat →
      ∃ t, Go (q20x E) s t ∧ t.pc = 471 ∧ t.r 0 = wide (dotk20 E E.htof (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 1, 2, 6, 7, 10, 12] → t.r q = s.r q := fun w gw pw kw zw => by
    obtain ⟨z, gz, pz, xz, rz, mz⟩ := q20x_b5 E w pw
    refine ⟨z, (g.trans gw).trans gz, pz, by rw [xz, zw, m, r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)], by rw [mz, kw.mem, m], fun q hq => ?_⟩
    have := kw.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rz q (by simp [hq]), this, r q (by simp [hq])]
  by_cases h : u.r 6 = 0
  · refine done u (.refl u) (by rw [p4, ite_eq_left h]) (Same.refl _ u) ?_
    rw [k7, h]; rfl
  · obtain ⟨b, gb, pb, b2, rb, mb, vb, w5⟩ := q20x_a9 E u (by rw [p4, ite_eq_right h])
    obtain ⟨w, gw, pw, kw, zw⟩ := parts2 (part20_avx E) b pb b2 (by rw [rb 6 (by decide)]; exact h) (K b fun q hq => vb q (List.mem_cons_of_mem _ hq)) (by show lane 32 (b.v 5) 0 = _; rw [w5, mb, rb 7 (by decide)])
    refine done w (gb.trans gw) pw ⟨kw.mem.trans mb, fun q hq => ?_⟩ ?_
    · have := kw.r q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [this, rb q (by simp [hq])]
    · rw [zw, vb 7 (by decide), k7, mb, rb 7 (by decide), rb 12 (by decide), rb 10 (by decide), rb 6 (by decide)]; rfl

theorem q20x_without (E : Env) (s : State) (hp : s.pc = 0x11d) : ∃ t, Go (q20x E) s t ∧ t.pc = 471 ∧ t.r 0 = wide (dotk20 E (soft E) (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧
    ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := by
  obtain ⟨u, g, p, r, m, k7, k8⟩ := q20x_e0 E s hp
  have p : u.pc = if u.r 6 = 0 then 0x1d3 else 0x133 := by rw [p, r 6 (by decide)]
  have done : ∀ w, Go (q20x E) u w → w.pc = 0x1d3 → Same [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] u w → lane 32 (w.v 7) 0 = dotk20 E (soft E) (fun x y => E.mul32 y x) u.mem (u.r 7) (u.r 12) (u.r 10) (u.r 6).toNat →
      ∃ t, Go (q20x E) s t ∧ t.pc = 471 ∧ t.r 0 = wide (dotk20 E (soft E) (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := fun w gw pw kw zw => by
    obtain ⟨z, gz, pz, xz, rz, mz⟩ := q20x_f6 E w pw
    refine ⟨z, (g.trans gw).trans gz, pz, by rw [xz, zw, m, r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)], by rw [mz, kw.mem, m], fun q hq => ?_⟩
    have := kw.r q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rz q (by simp [hq]), this, r q (by simp [hq])]
  by_cases h : u.r 6 = 0
  · refine done u (.refl u) (by rw [p, ite_eq_left h]) (Same.refl _ u) ?_
    rw [k7, h]; rfl
  · obtain ⟨b, gb, pb, b2, rb, mb, vb⟩ := q20x_e1 E u (by rw [p, ite_eq_right h])
    obtain ⟨w, gw, pw, kw, zw⟩ := parts2 (part20_plain E) b pb b2 (by rw [rb 6 (by decide)]; exact h) (by rw [vb]; exact k8) trivial
    refine done w (gb.trans gw) pw ⟨kw.mem.trans mb, fun q hq => ?_⟩ ?_
    · have := kw.r q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [this, rb q (by simp [hq])]
    · rw [zw, vb, k7, mb, rb 7 (by decide), rb 12 (by decide), rb 10 (by decide), rb 6 (by decide)]; rfl

/-- The loop of `dot` over blocks of Q2_0 on x86-64, wherever it is run from: rdi holds where the first block is, r12 where the numbers of b are, r10 their scales, rsi how many blocks
there are. It comes to its end; rax is `dotk20` of them, whatever the operations on numbers with a point give and whatever `cpuid` answers: with AVX2 the instruction makes 32 bits
of 16 (`htof`), without it a multiplication does (`soft`). Of the memory only the 4 bytes at 0x7ffffc may have changed (none of the numbers lies there), of the registers those of the
list and the vectors. -/
theorem dot_q20_x86 (E : Env) (s : State) (hp : s.pc = 0) (ha : ∀ i < 18 * (s.r 6).toNat, 4 ≤ (s.r 7 + BitVec.ofNat 64 i - 0x7ffffc).toNat) (hb : ∀ i < 64 * (s.r 6).toNat, 4 ≤ (s.r 12 + BitVec.ofNat 64 i - 0x7ffffc).toNat)
    (hsb : ∀ i < 8 * (s.r 6).toNat, 4 ≤ (s.r 10 + BitVec.ofNat 64 i - 0x7ffffc).toNat) :
    ∃ t cvt, (cvt = E.htof ∨ cvt = soft E) ∧ Go (q20x E) s t ∧ t.pc = 471 ∧ t.r 0 = wide (dotk20 E cvt (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat) ∧
      (∀ x, 4 ≤ (x - 0x7ffffc).toNat → t.mem x = s.mem x) ∧ ∀ q, q ∉ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12] → t.r q = s.r q := by
  obtain ⟨t, g, c, _, mt, r⟩ := q20x_begins E s hp
  have same : ∀ cvt, dotk20 E cvt (fun x y => E.mul32 y x) t.mem (t.r 7) (t.r 12) (t.r 10) (t.r 6).toNat = dotk20 E cvt (fun x y => E.mul32 y x) s.mem (s.r 7) (s.r 12) (s.r 10) (s.r 6).toNat := fun cvt => by
    rw [r 7 (by decide), r 12 (by decide), r 10 (by decide), r 6 (by decide)]
    exact dotk20_congr E cvt _ (fun i hi => mt _ (ha i hi)) (fun i hi => mt _ (hb i hi)) fun i hi => mt _ (hsb i hi)
  rcases c with c | c
  · obtain ⟨w, gw, pw, xw, mw, rw'⟩ := q20x_with E t c
    refine ⟨w, E.htof, .inl rfl, g.trans gw, pw, by rw [xw, same], fun x hx => by rw [mw, mt x hx], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [rw' q (by simp [hq]), r q (by simp [hq])]
  · obtain ⟨w, gw, pw, xw, mw, rw'⟩ := q20x_without E t c
    refine ⟨w, soft E, .inr rfl, g.trans gw, pw, by rw [xw, same], fun x hx => by rw [mw, mt x hx], fun q hq => ?_⟩
    have := rw' q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [this, r q (by simp [hq])]

end Ki.Vec
