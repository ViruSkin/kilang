import Ki.Code.HeapX86
/-! `arr-grow`, x86-64: made of the parts of `HeapX86.lean`. Written by experiment/dotproof/heap.py. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-! `arr-grow`: what stands between the parts, then the whole. -/
def arrGrowX_a : Code := [
  (0x0, "4989d9", fun s => s.keep 3 9 (s.r 3)),  -- mov r9,rbx
  (0x3, "4989c0", fun s => s.keep 3 8 (s.r 0)),  -- mov r8,rax
  (0x6, "4889f3", fun s => s.keep 3 3 (s.r 6)),  -- mov rbx,rsi
  (0x9, "4d8b11", fun s => s.load 3 10 (s.r 9)),  -- mov r10,QWORD PTR [r9]
  (0xc, "4d8b1a", fun s => s.load 3 11 (s.r 10)),  -- mov r11,QWORD PTR [r10]
  (0xf, "31c0", fun s => s.set 2 0 0),  -- xor eax,eax
  (0x11, "4d39d8", fun s => s.cmp 3 (s.r 8) (s.r 11)),  -- cmp r8,r11
  (0x14, "0f8645020000", fun s => s.jump 6 0x25f fun a b => !b.ult a),  -- jbe 0x25f
  (0x1a, "4c89d9", fun s => s.keep 3 1 (s.r 11))]  -- mov rcx,r11
  
def arrGrowX_b : Code := [
  (0x8b, "4889f8", fun s => s.keep 3 0 (s.r 7)),  -- mov rax,rdi
  (0x8e, "4c89c1", fun s => s.keep 3 1 (s.r 8))]  -- mov rcx,r8
  
def arrGrowX_c : Code := [
  (0xff, "4839f8", fun s => s.cmp 3 (s.r 0) (s.r 7)),  -- cmp rax,rdi
  (0x102, "0f8450010000", fun s => s.jump 6 0x258 fun a b => a == b)]  -- je 0x258
  
def arrGrowX_d : Code := [
  (0x18e, "4c89d6", fun s => s.keep 3 6 (s.r 10)),  -- mov rsi,r10
  (0x191, "4889c7", fun s => s.keep 3 7 (s.r 0)),  -- mov rdi,rax
  (0x194, "4c89d9", fun s => s.keep 3 1 (s.r 11)),  -- mov rcx,r11
  (0x197, "480fafcb", fun s => s.set 4 1 (s.r 1 * s.r 3)),  -- imul rcx,rbx
  (0x19b, "4883c108", fun s => s.set 4 1 (s.r 1 + 8)),  -- add rcx,0x8
  (0x19f, "f3a4", fun s => s.movs 2),  -- rep movs BYTE PTR [rdi],BYTE PTR [rsi]
  (0x1a1, "498901", fun s => s.store8 3 (s.r 9) (s.r 0)),  -- mov QWORD PTR [r9],rax
  (0x1a4, "4c89d9", fun s => s.keep 3 1 (s.r 11))]  -- mov rcx,r11
  
def arrGrowX_e : Code := [
  (0x255, "4d8b11", fun s => s.load 3 10 (s.r 9)),  -- mov r10,QWORD PTR [r9]
  (0x258, "4d8902", fun s => s.store8 3 (s.r 10) (s.r 8)),  -- mov QWORD PTR [r10],r8
  (0x25b, "498d4301", fun s => s.keep 4 0 (s.r 11 + 1))]  -- lea rax,[r11+0x1]
  
/-- `arr-grow`. -/
def arrGrowX (t : W) : Code := arrGrowX_a ++ ((fitX).move 29 ++ (arrGrowX_b ++ ((fitX).move 145 ++ (arrGrowX_c ++ ((takeX t).move 264 ++ (arrGrowX_d ++ ((fitX).move 423 ++ ((readyX t).move 533 ++ ((putX 10 "498912" "4c891439").move 586 ++ (arrGrowX_e))))))))))
theorem arrGrowX_bytes (t : W) : (arrGrowX t).fits 0 607 = true ∧ ((Ki.Code.ops.find? (·.name = "arr-grow")).map (·.code)) = some (arrGrowX t).bytes := by
  constructor
  · rw [show (arrGrowX t).fits 0 607 = (arrGrowX 0).fits 0 607 by simp only [arrGrowX, arrGrowX_a, arrGrowX_b, arrGrowX_c, arrGrowX_d, arrGrowX_e, fitX, takeX, readyX, putX, Code.move, List.map, List.map_append, List.cons_append, List.nil_append, Code.fits]]; decide +kernel
  · rw [show (arrGrowX t).bytes = (arrGrowX 0).bytes by simp only [arrGrowX, arrGrowX_a, arrGrowX_b, arrGrowX_c, arrGrowX_d, arrGrowX_e, fitX, takeX, readyX, putX, Code.bytes, Code.move, List.map, List.map_append]]; decide +kernel
/-- What the registers hold all the way: n, p, s, the array and how many elements it had. -/
def arrGrowXHolds (n p z a o : W) (s u : State) : Prop := u.r 8 = n ∧ u.r 9 = p ∧ u.r 3 = z ∧ u.r 10 = a ∧ u.r 11 = o ∧ Keeps [0, 1, 2, 3, 6, 7, 8, 9, 10, 11] s u
theorem arrGrowXHolds.keep {n p z a o : W} {s u w : State} {K : List Nat} (h : arrGrowXHolds n p z a o s u) (k : Keeps K u w)
    (i : ∀ q ∈ K, q ∈ [0, 1, 2, 3, 6, 7, 8, 9, 10, 11] ∧ q ≠ 8 ∧ q ≠ 9 ∧ q ≠ 3 ∧ q ≠ 10 ∧ q ≠ 11) : arrGrowXHolds n p z a o s w :=
  have e : ∀ q, (∀ x ∈ K, x ≠ q) → w.r q = u.r q := fun q hq => k q fun h => hq q h rfl
  ⟨(e _ fun x hx => (i x hx).2.1).trans h.1, (e _ fun x hx => (i x hx).2.2.1).trans h.2.1, (e _ fun x hx => (i x hx).2.2.2.1).trans h.2.2.1,
    (e _ fun x hx => (i x hx).2.2.2.2.1).trans h.2.2.2.1, (e _ fun x hx => (i x hx).2.2.2.2.2).trans h.2.2.2.2.1, h.2.2.2.2.2.trans (k.mono fun q hq => (i q hq).1)⟩
theorem arrGrowX_again (t : W) (u : State) (hp : u.pc = 0x8b) : Reach (arrGrowX t) u 0x91 fun w => w.r 0 = u.r 7 ∧ w.r 1 = u.r 8 ∧ w.mem = u.mem ∧ Keeps [0, 1] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 2 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, rfl, by rest⟩
theorem arrGrowX_same (t : W) (u : State) (hp : u.pc = 0xff) : Reach (arrGrowX t) u (if u.r 0 = u.r 7 then 0x258 else 0x108) fun w => w.mem = u.mem ∧ Keeps [] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  by_cases h : r 0 = r 7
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
theorem arrGrowX_copy (t : W) (u : State) (hp : u.pc = 0x18e) : Reach (arrGrowX t) u 0x1a7 fun w => w.mem = st8 (copyN u.mem (u.r 0) (u.r 10) (u.r 11 * u.r 3 + 8).toNat) (u.r 9) (u.r 0) ∧ w.r 1 = u.r 11 ∧ Keeps [1, 6, 7] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 8 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem arrGrowX_last (t : W) (u : State) (hp : u.pc = 0x255) : Reach (arrGrowX t) u 0x258 fun w => w.r 10 = wd u.mem (u.r 9) ∧ w.mem = u.mem ∧ Keeps [10] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem arrGrowX_end (t : W) (u : State) (hp : u.pc = 0x258) : Reach (arrGrowX t) u 607 fun w => w.r 0 = u.r 11 + 1 ∧ w.mem = st8 u.mem (u.r 10) (u.r 8) ∧ Keeps [0] u w := by
  obtain ⟨pc, r, v, fl, m⟩ := u
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 2 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

/-- `arr-grow` on x86-64 does what `growArr` says, or stops the program. -/
theorem arr_grow_x86 (t : W) (s : State) (hp : s.pc = 0) :
    Does (arrGrowX t) s 607 (growArr true (t) s.mem (s.r 3) (s.r 0) (s.r 6)) fun x u => u.r 0 = x.1 ∧ u.mem = x.2 ∧ Keeps [0, 1, 2, 3, 6, 7, 8, 9, 10, 11] s u := by
  unfold growArr
  simp only
  generalize ha : wd s.mem (s.r 3) = a
  generalize ho : wd s.mem a = o
  cases h1 : o.ult (s.r 0)
  · obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at ha ho h1 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [ha, ho, h1]
    exact ⟨rfl, rfl, rfl, by rest⟩
  rw [ite_eq_left rfl]
  have S1 : Reach (arrGrowX t) s 0x1d fun u => arrGrowXHolds (s.r 0) (s.r 3) (s.r 6) a o s u ∧ u.r 1 = o ∧ u.mem = s.mem := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at ha ho h1 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 9 refine Go.next rfl (by walks [ha, ho, h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩, rfl, rfl⟩
  generalize s.r 0 = n at S1 ⊢
  generalize s.r 3 = p at S1 ⊢
  generalize s.r 6 = z at S1 ⊢
  refine S1.does fun a1 pa1 ⟨H1, q1, m1⟩ => ?_
  have D1 : Does (arrGrowX t) a1 0x8b (fit o z) fun x w => w.r 6 = x.1 ∧ w.r 7 = x.2 ∧ w.mem = a1.mem ∧ Keeps [1, 2, 6, 7] a1 w := by
    have E := (fitX_does { a1 with pc := 0 } rfl).within (w := (arrGrowX t)) (a := arrGrowX_a) (b := arrGrowX_b ++ ((fitX).move 145 ++ (arrGrowX_c ++ ((takeX t).move 264 ++ (arrGrowX_d ++ ((fitX).move 423 ++ ((readyX t).move 533 ++ ((putX 10 "498912" "4c891439").move 586 ++ (arrGrowX_e))))))))) (p := 29) (p' := 139) rfl rfl rfl pa1 (by decide) rfl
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
  obtain ⟨a3, g3, pa3, l3, q3, m3, k3⟩ := arrGrowX_again t a2 pa2
  have H3 := H2.keep k3 (by decide)
  rw [H2.1] at q3
  have D3 : Does (arrGrowX t) a3 0xff (fit n z) fun x w => w.r 6 = x.1 ∧ w.r 7 = x.2 ∧ w.mem = a3.mem ∧ Keeps [1, 2, 6, 7] a3 w := by
    have E := (fitX_does { a3 with pc := 0 } rfl).within (w := (arrGrowX t)) (a := arrGrowX_a ++ ((fitX).move 29 ++ (arrGrowX_b))) (b := arrGrowX_c ++ ((takeX t).move 264 ++ (arrGrowX_d ++ ((fitX).move 423 ++ ((readyX t).move 533 ++ ((putX 10 "498912" "4c891439").move 586 ++ (arrGrowX_e))))))) (p := 145) (p' := 255) rfl rfl rfl pa3 (by decide) rfl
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
  have lb : a4.r 0 = x.2 := (k4 0 (by decide)).trans (l3.trans l2)
  have M4 : a4.mem = s.mem := (((m4.trans m3).trans m2).trans m1)
  obtain ⟨a5, g5, pa5, m5, k5⟩ := arrGrowX_same t a4 pa4
  have H5 := H4.keep k5 (by simp)
  rw [lb, l4] at pa5
  by_cases hl : x.2 = y.2
  · rw [ite_eq_left hl] at pa5 ⊢
    obtain ⟨a6, g6, pa6, r6, m6, k6⟩ := arrGrowX_end t a5 pa5
    refine ⟨a6, (G4.trans g5).trans g6, pa6, ?_, ?_, H5.2.2.2.2.2.trans (k6.mono (by decide))⟩
    · rw [r6, H5.2.2.2.2.1]
    · rw [m6, m5, M4, H5.2.2.2.1, H5.1]
  rw [ite_eq_right hl] at pa5 ⊢
  have D5 : Does (arrGrowX t) a5 0x18e (take (t) s.mem y.1 y.2) fun x w => w.r 0 = x.1 ∧ w.mem = x.2 ∧ Keeps [0, 1, 2] a5 w := by
    have E := (takeX_does t { a5 with pc := 0 } rfl).within (w := (arrGrowX t)) (a := arrGrowX_a ++ ((fitX).move 29 ++ (arrGrowX_b ++ ((fitX).move 145 ++ (arrGrowX_c))))) (b := arrGrowX_d ++ ((fitX).move 423 ++ ((readyX t).move 533 ++ ((putX 10 "498912" "4c891439").move 586 ++ (arrGrowX_e))))) (p := 264) (p' := 398) rfl rfl rfl pa5 (by decide) rfl
    simp only [k5 6 (by simp), k5 7 (by simp), c4, l4, m5, M4] at E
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
  obtain ⟨a7', g7', pa7', m7', q7', k7'⟩ := arrGrowX_copy t a6 pa6
  have H7' := H6.keep k7' (by decide)
  rw [m6, r6, H6.2.2.2.1, H6.2.2.2.2.1, H6.2.2.1, H6.2.1] at m7'
  rw [H6.2.2.2.2.1] at q7'
  have D7 : Does (arrGrowX t) a7' 0x215 (fit o z) fun x w => w.r 6 = x.1 ∧ w.r 7 = x.2 ∧ w.mem = a7'.mem ∧ Keeps [1, 2, 6, 7] a7' w := by
    have E := (fitX_does { a7' with pc := 0 } rfl).within (w := (arrGrowX t)) (a := arrGrowX_a ++ ((fitX).move 29 ++ (arrGrowX_b ++ ((fitX).move 145 ++ (arrGrowX_c ++ ((takeX t).move 264 ++ (arrGrowX_d))))))) (b := (readyX t).move 533 ++ ((putX 10 "498912" "4c891439").move 586 ++ (arrGrowX_e))) (p := 423) (p' := 533) rfl rfl rfl pa7' (by decide) rfl
    simp only [q7', H7'.2.2.1] at E
    exact E
  rw [f1] at D7
  obtain ⟨a7, g7'', pa7, c7, l7, m7, k7⟩ := D7
  have g7 := g7'.trans g7''
  have H7 := H7'.keep k7 (by decide)
  rw [m7'] at m7
  have E8 := (readyX_does t { a7 with pc := 0 } rfl).within (w := (arrGrowX t)) (a := arrGrowX_a ++ ((fitX).move 29 ++ (arrGrowX_b ++ ((fitX).move 145 ++ (arrGrowX_c ++ ((takeX t).move 264 ++ (arrGrowX_d ++ ((fitX).move 423)))))))) (b := (putX 10 "498912" "4c891439").move 586 ++ (arrGrowX_e)) (p := 533) (p' := 586) rfl rfl rfl pa7 (by decide) rfl
  obtain ⟨a8, g8, pa8, r8, m8, k8⟩ := E8
  have k8 : Keeps [1, 2] a7 a8 := k8
  have H8 := H7.keep k8 (by decide)
  have E9 := (putX_does 10 "498912" "4c891439" { a8 with pc := 0 } rfl (by decide)).within (w := (arrGrowX t)) (a := arrGrowX_a ++ ((fitX).move 29 ++ (arrGrowX_b ++ ((fitX).move 145 ++ (arrGrowX_c ++ ((takeX t).move 264 ++ (arrGrowX_d ++ ((fitX).move 423 ++ ((readyX t).move 533))))))))) (b := arrGrowX_e) (p := 586) (p' := 597) rfl rfl rfl pa8 (by decide) rfl
  obtain ⟨a9, g9, pa9, m9, k9⟩ := E9
  have k9 : Keeps [2] a8 a9 := k9
  have H9 := H8.keep k9 (by decide)
  have m9 : a9.mem = give (t) (st8 (copyN w.2 w.1 a (o * z + 8).toNat) p w.1) a x.2 := by
    refine m9.trans ?_
    try dsimp only at r8 m8
    dsimp only
    rw [r8, m8, H8.2.2.2.1, k8 7 (by decide), l7, m7, give_eq]
  obtain ⟨b1, u1, pb1, rb1, mb1, kb1⟩ := arrGrowX_last t a9 pa9
  have N1 : b1.r 8 = n ∧ b1.r 11 = o := ⟨(kb1 8 (by decide)).trans H9.1, (kb1 11 (by decide)).trans H9.2.2.2.2.1⟩
  obtain ⟨b2, u2, pb2, rb2, mb2, kb2⟩ := arrGrowX_end t b1 pb1
  refine ⟨b2, ((((G6.trans g7).trans g8).trans g9).trans u1).trans u2, pb2, ?_, ?_, (H9.2.2.2.2.2.trans (kb1.mono (by decide))).trans (kb2.mono (by decide))⟩
  · rw [rb2, N1.2]
  · rw [mb2, N1.1, rb1, mb1, m9]
    rw [H9.2.1]
    rfl

end Ki.Vec
