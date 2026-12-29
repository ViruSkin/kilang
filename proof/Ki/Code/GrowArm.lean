import Ki.Code.HeapArm
/-! `arr-grow`, AArch64: made of the parts of `HeapArm.lean`. Written by experiment/dotproof/heap.py. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-! `arr-grow`: what stands between the parts, then the whole. -/
def arrGrowA_a : Code := [
  (0x0, "f00300aa", fun s => s.keep 4 16 (s.r 0)),  -- mov x16, x0
  (0x4, "250040f9", fun s => s.load 4 5 (s.r 1)),  -- ldr x5, [x1]
  (0x8, "a30040f9", fun s => s.load 4 3 (s.r 5)),  -- ldr x3, [x5]
  (0xc, "000080d2", fun s => s.keep 4 0 0),  -- mov x0, #0
  (0x10, "1f0203eb", fun s => s.cmp 4 (s.r 16) (s.r 3)),  -- cmp x16, x3
  (0x14, "a90e0054", fun s => s.jump 4 0x1e8 fun a b => !b.ult a),  -- b.ls #468
  (0x18, "ec0303aa", fun s => s.keep 4 12 (s.r 3))]  -- mov x12, x3
  
def arrGrowA_b : Code := [
  (0x90, "e4030eaa", fun s => s.keep 4 4 (s.r 14)),  -- mov x4, x14
  (0x94, "ec0310aa", fun s => s.keep 4 12 (s.r 16))]  -- mov x12, x16
  
def arrGrowA_c : Code := [
  (0x10c, "9f000eeb", fun s => s.cmp 4 (s.r 4) (s.r 14)),  -- cmp x4, x14
  (0x110, "80060054", fun s => s.jump 4 0x1e0 fun a b => a == b)]  -- b.eq #208
  
def arrGrowA_d : Code := [
  (0x180, "667c029b", fun s => s.keep 4 6 (s.r 3 * (s.r 2))),  -- mul x6, x3, x2
  (0x184, "c6200091", fun s => s.keep 4 6 (s.r 6 + 8)),  -- add x6, x6, #8
  (0x188, "e70305aa", fun s => s.keep 4 7 (s.r 5)),  -- mov x7, x5
  (0x18c, "e80300aa", fun s => s.keep 4 8 (s.r 0)),  -- mov x8, x0
  (0x190, "ea144038", fun s => (s.keep 0 10 ((s.mem (s.r 7)).setWidth 64)).keep 4 7 (s.r 7 + 1)),  -- ldrb w10, [x7], #1
  (0x194, "0a150038", fun s => (s.store1 0 (s.r 8) ((s.r 10).setWidth 8)).keep 4 8 (s.r 8 + 1)),  -- strb w10, [x8], #1
  (0x198, "c60400d1", fun s => s.keep 4 6 (s.r 6 - 1)),  -- sub x6, x6, #1
  (0x19c, "a6ffffb5", fun s => s.on 4 0x190 ((s.r 6) != 0)),  -- cbnz x6, #-12
  (0x1a0, "200000f9", fun s => s.store8 4 (s.r 1) (s.r 0))]  -- str x0, [x1]
  
def arrGrowA_e : Code := [
  (0x1dc, "e50300aa", fun s => s.keep 4 5 (s.r 0)),  -- mov x5, x0
  (0x1e0, "b00000f9", fun s => s.store8 4 (s.r 5) (s.r 16)),  -- str x16, [x5]
  (0x1e4, "60040091", fun s => s.keep 4 0 (s.r 3 + 1))]  -- add x0, x3, #1
  
/-- `arr-grow`. -/
def arrGrowA (t : W) : Code := arrGrowA_a ++ ((fitA 2 "8c7d029b").move 28 ++ (arrGrowA_b ++ ((fitA 2 "8c7d029b").move 152 ++ (arrGrowA_c ++ ((takeA t 13 14 "20696ef8" "2a692ef8" "5f010deb" "00000dcb").move 276 ++ (arrGrowA_d ++ ((readyA t).move 420 ++ ((putA 5 4 "2a6964f8" "aa0000f9" "256924f8").move 464 ++ (arrGrowA_e)))))))))
theorem arrGrowA_bytes (t : W) : (arrGrowA t).fits 0 488 = true ∧ ((Ki.Code.ops.find? (·.name = "arm arr-grow")).map (·.code)) = some (arrGrowA t).bytes := by
  constructor
  · rw [show (arrGrowA t).fits 0 488 = (arrGrowA 0).fits 0 488 by simp only [arrGrowA, arrGrowA_a, arrGrowA_b, arrGrowA_c, arrGrowA_d, arrGrowA_e, fitA, takeA, readyA, putA, Code.move, List.map, List.map_append, List.cons_append, List.nil_append, Code.fits]]; decide +kernel
  · rw [show (arrGrowA t).bytes = (arrGrowA 0).bytes by simp only [arrGrowA, arrGrowA_a, arrGrowA_b, arrGrowA_c, arrGrowA_d, arrGrowA_e, fitA, takeA, readyA, putA, Code.bytes, Code.move, List.map, List.map_append]]; decide +kernel
/-- What the registers hold all the way: n, p, s, the array and how many elements it had. -/
def arrGrowAHolds (n p z a o : W) (s u : State) : Prop := u.r 16 = n ∧ u.r 1 = p ∧ u.r 2 = z ∧ u.r 5 = a ∧ u.r 3 = o ∧ Keeps [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] s u
theorem arrGrowAHolds.keep {n p z a o : W} {s u w : State} {K : List Nat} (h : arrGrowAHolds n p z a o s u) (k : Keeps K u w)
    (i : ∀ q ∈ K, q ∈ [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] ∧ q ≠ 16 ∧ q ≠ 1 ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 3) : arrGrowAHolds n p z a o s w :=
  have e : ∀ q, (∀ x ∈ K, x ≠ q) → w.r q = u.r q := fun q hq => k q fun h => hq q h rfl
  ⟨(e _ fun x hx => (i x hx).2.1).trans h.1, (e _ fun x hx => (i x hx).2.2.1).trans h.2.1, (e _ fun x hx => (i x hx).2.2.2.1).trans h.2.2.1,
    (e _ fun x hx => (i x hx).2.2.2.2.1).trans h.2.2.2.1, (e _ fun x hx => (i x hx).2.2.2.2.2).trans h.2.2.2.2.1, h.2.2.2.2.2.trans (k.mono fun q hq => (i q hq).1)⟩
theorem arrGrowA_again (t : W) (u : State) (hp : u.pc = 0x90) : Reach (arrGrowA t) u 0x98 fun w => w.r 4 = u.r 14 ∧ w.r 12 = u.r 16 ∧ w.mem = u.mem ∧ Keeps [4, 12] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 2 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, rfl, by rest⟩
theorem arrGrowA_same (t : W) (u : State) (hp : u.pc = 0x10c) : Reach (arrGrowA t) u (if u.r 4 = u.r 14 then 0x1e0 else 0x114) fun w => w.mem = u.mem ∧ Keeps [] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  by_cases h : r 4 = r 14
  · rw [ite_eq_left h]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine Go.next rfl (by walks [h]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, by rest⟩
  · rw [ite_eq_right h]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine Go.next rfl (by walks [h]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, by rest⟩
theorem arrGrowA_loop (t : W) : ∀ (n : Nat) (s : State), s.pc = 0x190 → (s.r 6).toNat = n + 1 →
    Reach (arrGrowA t) s 0x1a0 fun u => u.mem = copyN s.mem (s.r 8) (s.r 7) (n + 1) ∧ Keeps [6, 7, 8, 10] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h ⊢
    have h1 : r 6 - 1 = 0 := by bv_omega
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 4 refine Go.next rfl (by walks [h1, low_byte]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h ⊢
    have h1 : ¬ r 6 - 1 = 0 := by bv_omega
    have one : Reach (arrGrowA t) ⟨0x190, r, v, fl, m⟩ 0x190 fun u => u.r 6 = r 6 - 1 ∧ u.r 8 = r 8 + 1 ∧ u.r 7 = r 7 + 1 ∧ u.mem = st1 m (r 8) (m (r 7)) ∧ Keeps [6, 7, 8, 10] ⟨0x190, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 4 refine Go.next rfl (by walks [h1, low_byte]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun u pu ⟨u1, u2, u3, u4, u5⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [u1]; bv_omega)
    exact ⟨w, g, w1, by rw [w2, u2, u3, u4]; rfl, u5.trans w3⟩
theorem arrGrowA_copy (t : W) (u : State) (hp : u.pc = 0x180) (h : (u.r 3 * u.r 2 + 8).toNat ≠ 0) : Reach (arrGrowA t) u 0x1a4 fun w => w.mem = st8 (copyN u.mem (u.r 0) (u.r 5) (u.r 3 * u.r 2 + 8).toNat) (u.r 1) (u.r 0) ∧ Keeps [6, 7, 8, 10] u w := by
  have a : Reach (arrGrowA t) u 0x190 fun w => w.r 6 = (u.r 3 * u.r 2 + 8) ∧ w.r 8 = u.r 0 ∧ w.r 7 = u.r 5 ∧ w.mem = u.mem ∧ Keeps [6, 7, 8, 10] u w := by
    obtain ⟨pc, r, v, fl, m⟩ := u
    cases hp
    simp only
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 4 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
  refine a.trans fun a pa ⟨a1, a2, a3, a4, a5⟩ => ?_
  refine (arrGrowA_loop t ((u.r 3 * u.r 2 + 8).toNat - 1) a pa (by rw [a1]; omega)).trans fun b pb ⟨b1, b2⟩ => ?_
  rw [show (u.r 3 * u.r 2 + 8).toNat - 1 + 1 = (u.r 3 * u.r 2 + 8).toNat by omega, a2, a3, a4] at b1
  have k := a5.trans b2
  have e1 := k 0 (by decide); have e2 := k 1 (by decide)
  rw [← b1, ← e1, ← e2]
  have k' : ∀ w : State, Keeps [] b w → Keeps [6, 7, 8, 10] u w := fun w h => k.trans (h.mono (by simp))
  suffices h : Reach (arrGrowA t) b 0x1a4 fun w => w.mem = st8 b.mem (b.r 1) (b.r 0) ∧ Keeps [] b w from
    let ⟨w, g, p, x, y⟩ := h
    ⟨w, g, p, x, k' w y⟩
  obtain ⟨pc, r, v, fl, m⟩ := b
  cases pb
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, by rest⟩
theorem arrGrowA_last (t : W) (u : State) (hp : u.pc = 0x1dc) : Reach (arrGrowA t) u 0x1e0 fun w => w.r 5 = u.r 0 ∧ w.mem = u.mem ∧ Keeps [5] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem arrGrowA_end (t : W) (u : State) (hp : u.pc = 0x1e0) : Reach (arrGrowA t) u 488 fun w => w.r 0 = u.r 3 + 1 ∧ w.mem = st8 u.mem (u.r 5) (u.r 16) ∧ Keeps [0] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 2 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

/-- `arr-grow` on AArch64 does what `growArr` says, or stops the program. -/
theorem arr_grow_arm (t : W) (s : State) (hp : s.pc = 0) (hs : (s.r 2).toNat < 2 ^ 25)
    (room : (wd s.mem (wd s.mem (s.r 1))).ult (s.r 0) = true → ∀ y z, fit (s.r 0) (s.r 2) = some y → take (t) s.mem y.1 y.2 = some z → (wd (st8 (copyN z.2 z.1 (wd s.mem (s.r 1)) (wd (s.mem) (wd s.mem (s.r 1)) * s.r 2 + 8).toNat) (s.r 1) z.1) (t + 8)).toNat + 928 < 2 ^ 64) :
    Does (arrGrowA t) s 488 (growArr false (t) s.mem (s.r 1) (s.r 0) (s.r 2)) fun x u => u.r 0 = x.1 ∧ u.mem = x.2 ∧ Keeps [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] s u := by
  unfold growArr
  simp only
  generalize ha : wd s.mem (s.r 1) = a at room ⊢
  generalize ho : wd s.mem a = o at room ⊢
  cases h1 : o.ult (s.r 0)
  · obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at ha ho h1 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [ha, ho, h1]
    exact ⟨rfl, rfl, rfl, by rest⟩
  rw [ite_eq_left rfl]
  have S1 : Reach (arrGrowA t) s 0x1c fun u => arrGrowAHolds (s.r 0) (s.r 1) (s.r 2) a o s u ∧ u.r 12 = o ∧ u.mem = s.mem := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at ha ho h1 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [ha, ho, h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩, rfl, rfl⟩
  generalize s.r 0 = n at h1 room S1 ⊢
  generalize s.r 1 = p at room S1 ⊢
  generalize s.r 2 = z at hs room S1 ⊢
  refine S1.does fun a1 pa1 ⟨H1, q1, m1⟩ => ?_
  have D1 : Does (arrGrowA t) a1 0x90 (fit o z) fun x w => w.r 13 = x.1 ∧ w.r 14 = x.2 ∧ w.mem = a1.mem ∧ Keeps [12, 13, 14, 15] a1 w := by
    have E := (fitA_does 2 "8c7d029b" { a1 with pc := 0 } rfl (by decide)).within (w := (arrGrowA t)) (a := arrGrowA_a) (b := arrGrowA_b ++ ((fitA 2 "8c7d029b").move 152 ++ (arrGrowA_c ++ ((takeA t 13 14 "20696ef8" "2a692ef8" "5f010deb" "00000dcb").move 276 ++ (arrGrowA_d ++ ((readyA t).move 420 ++ ((putA 5 4 "2a6964f8" "aa0000f9" "256924f8").move 464 ++ (arrGrowA_e)))))))) (p := 28) (p' := 144) rfl rfl rfl pa1 (by decide) rfl
    simp only [q1, H1.2.2.1] at E
    exact E
  obtain ⟨a2, g2, h2⟩ := D1
  cases f1 : fit o z with
  | none => rw [f1] at h2; exact ⟨a2, g2, h2⟩
  | some x =>
  rw [f1] at h2
  obtain ⟨pa2, c2, l2, m2, k2⟩ := h2
  have H2 := H1.keep k2 (by decide)
  rw [Option.bind_some]
  obtain ⟨a3, g3, pa3, l3, q3, m3, k3⟩ := arrGrowA_again t a2 pa2
  have H3 := H2.keep k3 (by decide)
  rw [H2.1] at q3
  have D3 : Does (arrGrowA t) a3 0x10c (fit n z) fun x w => w.r 13 = x.1 ∧ w.r 14 = x.2 ∧ w.mem = a3.mem ∧ Keeps [12, 13, 14, 15] a3 w := by
    have E := (fitA_does 2 "8c7d029b" { a3 with pc := 0 } rfl (by decide)).within (w := (arrGrowA t)) (a := arrGrowA_a ++ ((fitA 2 "8c7d029b").move 28 ++ (arrGrowA_b))) (b := arrGrowA_c ++ ((takeA t 13 14 "20696ef8" "2a692ef8" "5f010deb" "00000dcb").move 276 ++ (arrGrowA_d ++ ((readyA t).move 420 ++ ((putA 5 4 "2a6964f8" "aa0000f9" "256924f8").move 464 ++ (arrGrowA_e)))))) (p := 152) (p' := 268) rfl rfl rfl pa3 (by decide) rfl
    simp only [q3, H3.2.2.1] at E
    exact E
  obtain ⟨a4, g4, h4⟩ := D3
  have G4 := (g2.trans g3).trans g4
  cases f2 : fit n z with
  | none => rw [f2] at h4; exact ⟨a4, G4, h4⟩
  | some y =>
  rw [f2] at h4
  obtain ⟨pa4, c4, l4, m4, k4⟩ := h4
  have H4 := H3.keep k4 (by decide)
  rw [Option.bind_some]
  have lb : a4.r 4 = x.2 := (k4 4 (by decide)).trans (l3.trans l2)
  have M4 : a4.mem = s.mem := (((m4.trans m3).trans m2).trans m1)
  obtain ⟨a5, g5, pa5, m5, k5⟩ := arrGrowA_same t a4 pa4
  have H5 := H4.keep k5 (by simp)
  rw [lb, l4] at pa5
  by_cases hl : x.2 = y.2
  · rw [ite_eq_left hl] at pa5 ⊢
    obtain ⟨a6, g6, pa6, r6, m6, k6⟩ := arrGrowA_end t a5 pa5
    refine ⟨a6, (G4.trans g5).trans g6, pa6, ?_, ?_, H5.2.2.2.2.2.trans (k6.mono (by decide))⟩
    · rw [r6, H5.2.2.2.2.1]
    · rw [m6, m5, M4, H5.2.2.2.1, H5.1]
  rw [ite_eq_right hl] at pa5 ⊢
  have D5 : Does (arrGrowA t) a5 0x180 (take (t) s.mem y.1 y.2) fun x w => w.r 0 = x.1 ∧ w.mem = x.2 ∧ Keeps [0, 9, 10, 11] a5 w := by
    have E := (takeA_does t 13 14 "20696ef8" "2a692ef8" "5f010deb" "00000dcb" { a5 with pc := 0 } rfl (by decide)).within (w := (arrGrowA t)) (a := arrGrowA_a ++ ((fitA 2 "8c7d029b").move 28 ++ (arrGrowA_b ++ ((fitA 2 "8c7d029b").move 152 ++ (arrGrowA_c))))) (b := arrGrowA_d ++ ((readyA t).move 420 ++ ((putA 5 4 "2a6964f8" "aa0000f9" "256924f8").move 464 ++ (arrGrowA_e)))) (p := 276) (p' := 384) rfl rfl rfl pa5 (by decide) rfl
    simp only [k5 13 (by simp), k5 14 (by simp), c4, l4, m5, M4] at E
    exact E
  obtain ⟨a6, g6, h6⟩ := D5
  have G6 := (G4.trans g5).trans g6
  cases f3 : take (t) s.mem y.1 y.2 with
  | none => rw [f3] at h6; exact ⟨a6, G6, h6⟩
  | some w =>
  rw [f3] at h6
  obtain ⟨pa6, r6, m6, k6⟩ := h6
  have H6 := H5.keep k6 (by decide)
  rw [Option.bind_some]
  have cp := (fit_count hs f1).1
  obtain ⟨a7, g7, pa7, m7, k7⟩ := arrGrowA_copy t a6 pa6 (by rw [H6.2.2.2.2.1, H6.2.2.1, cp]; omega)
  have H7 := H6.keep k7 (by decide)
  rw [m6, r6, H6.2.2.2.1, H6.2.2.2.2.1, H6.2.2.1, H6.2.1] at m7
  have l7 : a7.r 4 = x.2 := (k7 4 (by decide)).trans ((k6 4 (by decide)).trans ((k5 4 (by simp)).trans lb))
  have rm := room h1 y w f2 f3
  rw [← m7] at rm
  have r7 : a7.r 0 = w.1 := (k7 0 (by decide)).trans r6
  have E8 := (readyA_does t { a7 with pc := 0 } rfl (by simp only; exact rm)).within (w := (arrGrowA t)) (a := arrGrowA_a ++ ((fitA 2 "8c7d029b").move 28 ++ (arrGrowA_b ++ ((fitA 2 "8c7d029b").move 152 ++ (arrGrowA_c ++ ((takeA t 13 14 "20696ef8" "2a692ef8" "5f010deb" "00000dcb").move 276 ++ (arrGrowA_d))))))) (b := (putA 5 4 "2a6964f8" "aa0000f9" "256924f8").move 464 ++ (arrGrowA_e)) (p := 420) (p' := 464) rfl rfl rfl pa7 (by decide) rfl
  obtain ⟨a8, g8, pa8, r8, m8, k8⟩ := E8
  have k8 : Keeps [9, 10, 11] a7 a8 := k8
  have H8 := H7.keep k8 (by decide)
  have E9 := (putA_does 5 4 "2a6964f8" "aa0000f9" "256924f8" { a8 with pc := 0 } rfl (by decide)).within (w := (arrGrowA t)) (a := arrGrowA_a ++ ((fitA 2 "8c7d029b").move 28 ++ (arrGrowA_b ++ ((fitA 2 "8c7d029b").move 152 ++ (arrGrowA_c ++ ((takeA t 13 14 "20696ef8" "2a692ef8" "5f010deb" "00000dcb").move 276 ++ (arrGrowA_d ++ ((readyA t).move 420)))))))) (b := arrGrowA_e) (p := 464) (p' := 476) rfl rfl rfl pa8 (by decide) rfl
  obtain ⟨a9, g9, pa9, m9, k9⟩ := E9
  have k9 : Keeps [10] a8 a9 := k9
  have H9 := H8.keep k9 (by decide)
  have m9 : a9.mem = give (t) (st8 (copyN w.2 w.1 a (o * z + 8).toNat) p w.1) a x.2 := by
    refine m9.trans ?_
    try dsimp only at r8 m8
    dsimp only
    rw [r8, m8, H8.2.2.2.1, k8 4 (by decide), l7, m7, give_eq]
  obtain ⟨b1, u1, pb1, rb1, mb1, kb1⟩ := arrGrowA_last t a9 pa9
  have N1 : b1.r 16 = n ∧ b1.r 3 = o := ⟨(kb1 16 (by decide)).trans H9.1, (kb1 3 (by decide)).trans H9.2.2.2.2.1⟩
  obtain ⟨b2, u2, pb2, rb2, mb2, kb2⟩ := arrGrowA_end t b1 pb1
  refine ⟨b2, ((((G6.trans g7).trans g8).trans g9).trans u1).trans u2, pb2, ?_, ?_, (H9.2.2.2.2.2.trans (kb1.mono (by decide))).trans (kb2.mono (by decide))⟩
  · rw [rb2, N1.2]
  · rw [mb2, N1.1, rb1, mb1, m9]
    rw [k9 0 (by decide), k8 0 (by decide), r7]
    rfl

end Ki.Vec
