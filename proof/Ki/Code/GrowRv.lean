import Ki.Code.HeapRv
/-! `arr-grow`, RISC-V: made of the parts of `HeapRv.lean`. Written by experiment/dotproof/heap.py. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-! `arr-grow`: what stands between the parts, then the whole. -/
def arrGrowR_a : Code := [
  (0x0, "93060500", fun s => s.keep 4 13 (s.r 10)),  -- mv a3, a0
  (0x4, "03b70500", fun s => s.load 4 14 (s.r 11)),  -- ld a4, 0(a1)
  (0x8, "83370700", fun s => s.load 4 15 (s.r 14)),  -- ld a5, 0(a4)
  (0xc, "13050000", fun s => s.keep 4 10 0),  -- li a0, 0
  (0x10, "63f6d71c", fun s => s.on 4 0x1dc (!(s.r 15).ult (s.r 13))),  -- bgeu a5, a3, 460
  (0x14, "138e0700", fun s => s.keep 4 28 (s.r 15))]  -- mv t3, a5
  
def arrGrowR_b : Code := [
  (0x84, "13080f00", fun s => s.keep 4 16 (s.r 30)),  -- mv a6, t5
  (0x88, "138e0600", fun s => s.keep 4 28 (s.r 13))]  -- mv t3, a3
  
def arrGrowR_c : Code := [
  (0xf8, "630ee80d", fun s => s.on 4 0x1d4 ((s.r 16) == (s.r 30)))]  -- beq a6, t5, 220
  
def arrGrowR_d : Code := [
  (0x16c, "338ec702", fun s => s.keep 4 28 (s.r 15 * (s.r 12))),  -- mul t3, a5, a2
  (0x170, "130e8e00", fun s => s.keep 4 28 (s.r 28 + 8)),  -- addi t3, t3, 8
  (0x174, "930e0700", fun s => s.keep 4 29 (s.r 14)),  -- mv t4, a4
  (0x178, "930f0500", fun s => s.keep 4 31 (s.r 10)),  -- mv t6, a0
  (0x17c, "03c30e00", fun s => s.keep 4 6 ((s.mem (s.r 29)).setWidth 64)),  -- lbu t1, 0(t4)
  (0x180, "23806f00", fun s => s.store1 4 (s.r 31) ((s.r 6).setWidth 8)),  -- sb t1, 0(t6)
  (0x184, "938e1e00", fun s => s.keep 4 29 (s.r 29 + 1)),  -- addi t4, t4, 1
  (0x188, "938f1f00", fun s => s.keep 4 31 (s.r 31 + 1)),  -- addi t6, t6, 1
  (0x18c, "130efeff", fun s => s.keep 4 28 (s.r 28 - 1)),  -- addi t3, t3, -1
  (0x190, "e3160efe", fun s => s.on 4 0x17c ((s.r 28) != 0)),  -- bnez t3, -20
  (0x194, "23b0a500", fun s => s.store8 4 (s.r 11) (s.r 10))]  -- sd a0, 0(a1)
  
def arrGrowR_e : Code := [
  (0x1d0, "13070500", fun s => s.keep 4 14 (s.r 10)),  -- mv a4, a0
  (0x1d4, "2330d700", fun s => s.store8 4 (s.r 14) (s.r 13)),  -- sd a3, 0(a4)
  (0x1d8, "13851700", fun s => s.keep 4 10 (s.r 15 + 1))]  -- addi a0, a5, 1
  
/-- `arr-grow`. -/
def arrGrowR : Code := arrGrowR_a ++ ((fitR 12 "330ece02").move 24 ++ (arrGrowR_b ++ ((fitR 12 "330ece02").move 140 ++ (arrGrowR_c ++ ((takeR 29 30 "b383e201" "6378d301" "3305d541").move 252 ++ (arrGrowR_d ++ ((readyR).move 408 ++ ((putR 14 16 "b3830201" "23306700" "23b0e300").move 448 ++ (arrGrowR_e)))))))))
theorem arrGrowR_bytes : arrGrowR.fits 0 476 = true ∧ ((Ki.Code.ops.find? (·.name = "rv arr-grow")).map (·.code)) = some arrGrowR.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- What the registers hold all the way: n, p, s, the array and how many elements it had. -/
def arrGrowRHolds (n p z a o : W) (s u : State) : Prop := u.r 13 = n ∧ u.r 11 = p ∧ u.r 12 = z ∧ u.r 14 = a ∧ u.r 15 = o ∧ Keeps [5, 6, 7, 10, 13, 14, 15, 16, 28, 29, 30, 31] s u
theorem arrGrowRHolds.keep {n p z a o : W} {s u w : State} {K : List Nat} (h : arrGrowRHolds n p z a o s u) (k : Keeps K u w)
    (i : ∀ q ∈ K, q ∈ [5, 6, 7, 10, 13, 14, 15, 16, 28, 29, 30, 31] ∧ q ≠ 13 ∧ q ≠ 11 ∧ q ≠ 12 ∧ q ≠ 14 ∧ q ≠ 15) : arrGrowRHolds n p z a o s w :=
  have e : ∀ q, (∀ x ∈ K, x ≠ q) → w.r q = u.r q := fun q hq => k q fun h => hq q h rfl
  ⟨(e _ fun x hx => (i x hx).2.1).trans h.1, (e _ fun x hx => (i x hx).2.2.1).trans h.2.1, (e _ fun x hx => (i x hx).2.2.2.1).trans h.2.2.1,
    (e _ fun x hx => (i x hx).2.2.2.2.1).trans h.2.2.2.1, (e _ fun x hx => (i x hx).2.2.2.2.2).trans h.2.2.2.2.1, h.2.2.2.2.2.trans (k.mono fun q hq => (i q hq).1)⟩
theorem arrGrowR_again (u : State) (hp : u.pc = 0x84) : Reach (arrGrowR) u 0x8c fun w => w.r 16 = u.r 30 ∧ w.r 28 = u.r 13 ∧ w.mem = u.mem ∧ Keeps [16, 28] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 2 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, rfl, by rest⟩
theorem arrGrowR_same (u : State) (hp : u.pc = 0xf8) : Reach (arrGrowR) u (if u.r 16 = u.r 30 then 0x1d4 else 0xfc) fun w => w.mem = u.mem ∧ Keeps [] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  by_cases h : r 16 = r 30
  · rw [ite_eq_left h]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 1 refine Go.next rfl (by walks [h]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, by rest⟩
  · rw [ite_eq_right h]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 1 refine Go.next rfl (by walks [h]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, by rest⟩
theorem arrGrowR_loop : ∀ (n : Nat) (s : State), s.pc = 0x17c → (s.r 28).toNat = n + 1 →
    Reach (arrGrowR) s 0x194 fun u => u.mem = copyN s.mem (s.r 31) (s.r 29) (n + 1) ∧ Keeps [6, 28, 29, 31] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h ⊢
    have h1 : r 28 - 1 = 0 := by bv_omega
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks [h1, low_byte]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h ⊢
    have h1 : ¬ r 28 - 1 = 0 := by bv_omega
    have one : Reach (arrGrowR) ⟨0x17c, r, v, fl, m⟩ 0x17c fun u => u.r 28 = r 28 - 1 ∧ u.r 31 = r 31 + 1 ∧ u.r 29 = r 29 + 1 ∧ u.mem = st1 m (r 31) (m (r 29)) ∧ Keeps [6, 28, 29, 31] ⟨0x17c, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 6 refine Go.next rfl (by walks [h1, low_byte]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun u pu ⟨u1, u2, u3, u4, u5⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [u1]; bv_omega)
    exact ⟨w, g, w1, by rw [w2, u2, u3, u4]; rfl, u5.trans w3⟩
theorem arrGrowR_copy (u : State) (hp : u.pc = 0x16c) (h : (u.r 15 * u.r 12 + 8).toNat ≠ 0) : Reach (arrGrowR) u 0x198 fun w => w.mem = st8 (copyN u.mem (u.r 10) (u.r 14) (u.r 15 * u.r 12 + 8).toNat) (u.r 11) (u.r 10) ∧ Keeps [6, 28, 29, 31] u w := by
  have a : Reach (arrGrowR) u 0x17c fun w => w.r 28 = (u.r 15 * u.r 12 + 8) ∧ w.r 31 = u.r 10 ∧ w.r 29 = u.r 14 ∧ w.mem = u.mem ∧ Keeps [6, 28, 29, 31] u w := by
    obtain ⟨pc, r, v, fl, m⟩ := u
    cases hp
    simp only
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 4 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
  refine a.trans fun a pa ⟨a1, a2, a3, a4, a5⟩ => ?_
  refine (arrGrowR_loop ((u.r 15 * u.r 12 + 8).toNat - 1) a pa (by rw [a1]; omega)).trans fun b pb ⟨b1, b2⟩ => ?_
  rw [show (u.r 15 * u.r 12 + 8).toNat - 1 + 1 = (u.r 15 * u.r 12 + 8).toNat by omega, a2, a3, a4] at b1
  have k := a5.trans b2
  have e1 := k 10 (by decide); have e2 := k 11 (by decide)
  rw [← b1, ← e1, ← e2]
  have k' : ∀ w : State, Keeps [] b w → Keeps [6, 28, 29, 31] u w := fun w h => k.trans (h.mono (by simp))
  suffices h : Reach (arrGrowR) b 0x198 fun w => w.mem = st8 b.mem (b.r 11) (b.r 10) ∧ Keeps [] b w from
    let ⟨w, g, p, x, y⟩ := h
    ⟨w, g, p, x, k' w y⟩
  obtain ⟨pc, r, v, fl, m⟩ := b
  cases pb
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, by rest⟩
theorem arrGrowR_last (u : State) (hp : u.pc = 0x1d0) : Reach (arrGrowR) u 0x1d4 fun w => w.r 14 = u.r 10 ∧ w.mem = u.mem ∧ Keeps [14] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem arrGrowR_end (u : State) (hp : u.pc = 0x1d4) : Reach (arrGrowR) u 476 fun w => w.r 10 = u.r 15 + 1 ∧ w.mem = st8 u.mem (u.r 14) (u.r 13) ∧ Keeps [10] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 2 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

/-- `arr-grow` on RISC-V does what `growArr` says, or stops the program. -/
theorem arr_grow_rv (s : State) (hp : s.pc = 0) (hs : (s.r 12).toNat < 2 ^ 25)
    (room : (wd s.mem (wd s.mem (s.r 11))).ult (s.r 10) = true → ∀ y z, fit (s.r 10) (s.r 12) = some y → take (s.r 4) s.mem y.1 y.2 = some z → (wd (st8 (copyN z.2 z.1 (wd s.mem (s.r 11)) (wd (s.mem) (wd s.mem (s.r 11)) * s.r 12 + 8).toNat) (s.r 11) z.1) (s.r 4 + 8)).toNat + 928 < 2 ^ 64) :
    Does (arrGrowR) s 476 (growArr false (s.r 4) s.mem (s.r 11) (s.r 10) (s.r 12)) fun x u => u.r 10 = x.1 ∧ u.mem = x.2 ∧ Keeps [5, 6, 7, 10, 13, 14, 15, 16, 28, 29, 30, 31] s u := by
  unfold growArr
  simp only
  generalize ha : wd s.mem (s.r 11) = a at room ⊢
  generalize ho : wd s.mem a = o at room ⊢
  cases h1 : o.ult (s.r 10)
  · obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at ha ho h1 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [ha, ho, h1]
    exact ⟨rfl, rfl, rfl, by rest⟩
  rw [ite_eq_left rfl]
  have S1 : Reach (arrGrowR) s 0x18 fun u => arrGrowRHolds (s.r 10) (s.r 11) (s.r 12) a o s u ∧ u.r 28 = o ∧ u.mem = s.mem := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at ha ho h1 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks [ha, ho, h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩, rfl, rfl⟩
  generalize s.r 10 = n at h1 room S1 ⊢
  generalize s.r 11 = p at room S1 ⊢
  generalize s.r 12 = z at hs room S1 ⊢
  refine S1.does fun a1 pa1 ⟨H1, q1, m1⟩ => ?_
  have D1 : Does (arrGrowR) a1 0x84 (fit o z) fun x w => w.r 29 = x.1 ∧ w.r 30 = x.2 ∧ w.mem = a1.mem ∧ Keeps [28, 29, 30, 31] a1 w := by
    have E := (fitR_does 12 "330ece02" { a1 with pc := 0 } rfl (by decide) (by simp only; rw [H1.2.2.1]; exact hs)).within (w := (arrGrowR)) (a := arrGrowR_a) (b := arrGrowR_b ++ ((fitR 12 "330ece02").move 140 ++ (arrGrowR_c ++ ((takeR 29 30 "b383e201" "6378d301" "3305d541").move 252 ++ (arrGrowR_d ++ ((readyR).move 408 ++ ((putR 14 16 "b3830201" "23306700" "23b0e300").move 448 ++ (arrGrowR_e)))))))) (p := 24) (p' := 132) rfl rfl rfl pa1 (by decide) rfl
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
  obtain ⟨a3, g3, pa3, l3, q3, m3, k3⟩ := arrGrowR_again a2 pa2
  have H3 := H2.keep k3 (by decide)
  rw [H2.1] at q3
  have D3 : Does (arrGrowR) a3 0xf8 (fit n z) fun x w => w.r 29 = x.1 ∧ w.r 30 = x.2 ∧ w.mem = a3.mem ∧ Keeps [28, 29, 30, 31] a3 w := by
    have E := (fitR_does 12 "330ece02" { a3 with pc := 0 } rfl (by decide) (by simp only; rw [H3.2.2.1]; exact hs)).within (w := (arrGrowR)) (a := arrGrowR_a ++ ((fitR 12 "330ece02").move 24 ++ (arrGrowR_b))) (b := arrGrowR_c ++ ((takeR 29 30 "b383e201" "6378d301" "3305d541").move 252 ++ (arrGrowR_d ++ ((readyR).move 408 ++ ((putR 14 16 "b3830201" "23306700" "23b0e300").move 448 ++ (arrGrowR_e)))))) (p := 140) (p' := 248) rfl rfl rfl pa3 (by decide) rfl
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
  have lb : a4.r 16 = x.2 := (k4 16 (by decide)).trans (l3.trans l2)
  have M4 : a4.mem = s.mem := (((m4.trans m3).trans m2).trans m1)
  obtain ⟨a5, g5, pa5, m5, k5⟩ := arrGrowR_same a4 pa4
  have H5 := H4.keep k5 (by simp)
  rw [lb, l4] at pa5
  by_cases hl : x.2 = y.2
  · rw [ite_eq_left hl] at pa5 ⊢
    obtain ⟨a6, g6, pa6, r6, m6, k6⟩ := arrGrowR_end a5 pa5
    refine ⟨a6, (G4.trans g5).trans g6, pa6, ?_, ?_, H5.2.2.2.2.2.trans (k6.mono (by decide))⟩
    · rw [r6, H5.2.2.2.2.1]
    · rw [m6, m5, M4, H5.2.2.2.1, H5.1]
  rw [ite_eq_right hl] at pa5 ⊢
  have D5 : Does (arrGrowR) a5 0x16c (take (s.r 4) s.mem y.1 y.2) fun x w => w.r 10 = x.1 ∧ w.mem = x.2 ∧ Keeps [5, 6, 7, 10] a5 w := by
    have E := (takeR_does 29 30 "b383e201" "6378d301" "3305d541" { a5 with pc := 0 } rfl (by decide)).within (w := (arrGrowR)) (a := arrGrowR_a ++ ((fitR 12 "330ece02").move 24 ++ (arrGrowR_b ++ ((fitR 12 "330ece02").move 140 ++ (arrGrowR_c))))) (b := arrGrowR_d ++ ((readyR).move 408 ++ ((putR 14 16 "b3830201" "23306700" "23b0e300").move 448 ++ (arrGrowR_e)))) (p := 252) (p' := 364) rfl rfl rfl pa5 (by decide) rfl
    simp only [k5 29 (by simp), k5 30 (by simp), c4, l4, m5, M4, H5.2.2.2.2.2 4 (by decide)] at E
    exact E
  obtain ⟨a6, g6, h6⟩ := D5
  have G6 := (G4.trans g5).trans g6
  cases f3 : take (s.r 4) s.mem y.1 y.2 with
  | none => rw [f3] at h6; exact ⟨a6, G6, h6⟩
  | some w =>
  rw [f3] at h6
  obtain ⟨pa6, r6, m6, k6⟩ := h6
  have H6 := H5.keep k6 (by decide)
  rw [Option.bind_some]
  have cp := (fit_count hs f1).1
  obtain ⟨a7, g7, pa7, m7, k7⟩ := arrGrowR_copy a6 pa6 (by rw [H6.2.2.2.2.1, H6.2.2.1, cp]; omega)
  have H7 := H6.keep k7 (by decide)
  rw [m6, r6, H6.2.2.2.1, H6.2.2.2.2.1, H6.2.2.1, H6.2.1] at m7
  have l7 : a7.r 16 = x.2 := (k7 16 (by decide)).trans ((k6 16 (by decide)).trans ((k5 16 (by simp)).trans lb))
  have rm := room h1 y w f2 f3
  rw [← m7] at rm
  have r7 : a7.r 10 = w.1 := (k7 10 (by decide)).trans r6
  have E8 := (readyR_does { a7 with pc := 0 } rfl (by simp only; rw [(H7.2.2.2.2.2 4 (by decide))]; exact rm)).within (w := (arrGrowR)) (a := arrGrowR_a ++ ((fitR 12 "330ece02").move 24 ++ (arrGrowR_b ++ ((fitR 12 "330ece02").move 140 ++ (arrGrowR_c ++ ((takeR 29 30 "b383e201" "6378d301" "3305d541").move 252 ++ (arrGrowR_d))))))) (b := (putR 14 16 "b3830201" "23306700" "23b0e300").move 448 ++ (arrGrowR_e)) (p := 408) (p' := 448) rfl rfl rfl pa7 (by decide) rfl
  obtain ⟨a8, g8, pa8, r8, m8, k8⟩ := E8
  have k8 : Keeps [5, 6, 7] a7 a8 := k8
  have H8 := H7.keep k8 (by decide)
  have E9 := (putR_does 14 16 "b3830201" "23306700" "23b0e300" { a8 with pc := 0 } rfl (by decide)).within (w := (arrGrowR)) (a := arrGrowR_a ++ ((fitR 12 "330ece02").move 24 ++ (arrGrowR_b ++ ((fitR 12 "330ece02").move 140 ++ (arrGrowR_c ++ ((takeR 29 30 "b383e201" "6378d301" "3305d541").move 252 ++ (arrGrowR_d ++ ((readyR).move 408)))))))) (b := arrGrowR_e) (p := 448) (p' := 464) rfl rfl rfl pa8 (by decide) rfl
  obtain ⟨a9, g9, pa9, m9, k9⟩ := E9
  have k9 : Keeps [6, 7] a8 a9 := k9
  have H9 := H8.keep k9 (by decide)
  have m9 : a9.mem = give (s.r 4) (st8 (copyN w.2 w.1 a (o * z + 8).toNat) p w.1) a x.2 := by
    refine m9.trans ?_
    try dsimp only at r8 m8
    dsimp only
    rw [r8, m8, H8.2.2.2.1, k8 16 (by decide), l7, m7, H7.2.2.2.2.2 4 (by decide), give_eq]
  obtain ⟨b1, u1, pb1, rb1, mb1, kb1⟩ := arrGrowR_last a9 pa9
  have N1 : b1.r 13 = n ∧ b1.r 15 = o := ⟨(kb1 13 (by decide)).trans H9.1, (kb1 15 (by decide)).trans H9.2.2.2.2.1⟩
  obtain ⟨b2, u2, pb2, rb2, mb2, kb2⟩ := arrGrowR_end b1 pb1
  refine ⟨b2, ((((G6.trans g7).trans g8).trans g9).trans u1).trans u2, pb2, ?_, ?_, (H9.2.2.2.2.2.trans (kb1.mono (by decide))).trans (kb2.mono (by decide))⟩
  · rw [rb2, N1.2]
  · rw [mb2, N1.1, rb1, mb1, m9]
    rw [k9 10 (by decide), k8 10 (by decide), r7]
    rfl

end Ki.Vec
