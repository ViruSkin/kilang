import Ki.Code.Walk
/-! The cells of `box` and the arrays of the heap, x86-64: the instructions of `box-take`, `box-give`, `arr-new`, `arr-free` in parts, and that they do what `take`, `give`
and `fit` of `Heap.lean` say. Written by experiment/dotproof/heap.py; what each instruction does stands beside its bytes. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-- A cell; t is the base of fs. -/
def takeX (t : W) : Code := [
  (0x0, "64488b0c2508000000", fun s => s.load 9 1 (t + 8)),  -- mov rcx,QWORD PTR fs:0x8
  (0x9, "4883b99000000000", fun s => s.cmp 8 (wd s.mem (s.r 1 + 144)) 0),  -- cmp QWORD PTR [rcx+0x90],0x0
  (0x11, "7412", fun s => s.jump 2 0x25 fun a b => a == b),  -- je 0x25
  (0x13, "488b0439", fun s => s.load 4 0 (s.r 1 + s.r 7)),  -- mov rax,QWORD PTR [rcx+rdi*1]
  (0x17, "4885c0", fun s => s.cmp 3 (s.r 0) 0),  -- test rax,rax
  (0x1a, "7409", fun s => s.jump 2 0x25 fun a b => a == b),  -- je 0x25
  (0x1c, "488b10", fun s => s.load 3 2 (s.r 0)),  -- mov rdx,QWORD PTR [rax]
  (0x1f, "48891439", fun s => s.store8 4 (s.r 1 + s.r 7) (s.r 2)),  -- mov QWORD PTR [rcx+rdi*1],rdx
  (0x23, "eb61", fun s => { s with pc := 0x86 }),  -- jmp 0x86
  (0x25, "488b8180000000", fun s => s.load 7 0 (s.r 1 + 128)),  -- mov rax,QWORD PTR [rcx+0x80]
  (0x2c, "4885c0", fun s => s.cmp 3 (s.r 0) 0),  -- test rax,rax
  (0x2f, "7530", fun s => s.jump 2 0x61 fun a b => a != b),  -- jne 0x61
  (0x31, "4889ca", fun s => s.keep 3 2 (s.r 1)),  -- mov rdx,rcx
  (0x34, "48c1ea20", fun s => (s.keep 4 2 (s.r 2 >>> 32)).cmp 0 (s.r 2 >>> 32) 0),  -- shr rdx,0x20
  (0x38, "7416", fun s => s.jump 2 0x50 fun a b => a == b),  -- je 0x50
  (0x3a, "48b8000000003c000000", fun s => s.keep 10 0 0x3c00000000),  -- movabs rax,0x3c00000000
  (0x44, "48ba0000000030000000", fun s => s.keep 10 2 0x3000000000),  -- movabs rdx,0x3000000000
  (0x4e, "eb0a", fun s => { s with pc := 0x5a }),  -- jmp 0x5a
  (0x50, "b800000040", fun s => s.keep 5 0 0x40000000),  -- mov eax,0x40000000
  (0x55, "ba00000030", fun s => s.keep 5 2 0x30000000),  -- mov edx,0x30000000
  (0x5a, "48899188000000", fun s => s.store8 7 (s.r 1 + 136) (s.r 2)),  -- mov QWORD PTR [rcx+0x88],rdx
  (0x61, "4889c2", fun s => s.keep 3 2 (s.r 0)),  -- mov rdx,rax
  (0x64, "482b9188000000", fun s => s.set 7 2 (s.r 2 - wd s.mem (s.r 1 + 136))),  -- sub rdx,QWORD PTR [rcx+0x88]
  (0x6b, "4839f2", fun s => s.cmp 3 (s.r 2) (s.r 6)),  -- cmp rdx,rsi
  (0x6e, "730c", fun s => s.jump 2 0x7c fun a b => !a.ult b),  -- jae 0x7c
  (0x70, "bf______00b83c000000cc90", fun s => s.halt),  -- the program stops: exit, with the line
  (0x7c, "4829f0", fun s => (s.keep 3 0 (s.r 0 - s.r 6)).cmp 0 (s.r 0) (s.r 6)),  -- sub rax,rsi
  (0x7f, "48898180000000", fun s => s.store8 7 (s.r 1 + 128) (s.r 0))]  -- mov QWORD PTR [rcx+0x80],rax

/-- No cell in the list, or no lists. -/
theorem takeX_none (t : W) (s : State) (hp : s.pc = 0) (hl : ¬ (wd s.mem (wd s.mem (t + 8) + 144) ≠ 0 ∧ wd s.mem (wd s.mem (t + 8) + s.r 7) ≠ 0)) :
    Reach (takeX t) s 0x25 fun u => u.r 1 = wd s.mem (t + 8) ∧ u.mem = s.mem ∧ Keeps [0, 1, 2] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only at hl ⊢
  by_cases h1 : wd m (wd m (t + 8) + 144) = 0
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 3 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
  · have h2 : wd m (wd m (t + 8) + r 7) = 0 := Classical.byContradiction fun h2 => hl ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
/-- The free address, and the lowest one set if this is the first cell. -/
theorem takeX_free (t : W) (s : State) (hp : s.pc = 0x25) :
    Reach (takeX t) s 0x61 fun u => u.r 0 = (if wd s.mem (s.r 1 + 128) = 0 then highest (s.r 1) else wd s.mem (s.r 1 + 128)) ∧
      u.mem = (if wd s.mem (s.r 1 + 128) = 0 then st8 s.mem (s.r 1 + 136) (lowest (s.r 1)) else s.mem) ∧ Keeps [0, 2] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  by_cases h1 : wd m (r 1 + 128) = 0
  · simp only [h1, ite_true]
    by_cases h2 : r 1 >>> 32 = 0
    · simp only [highest, lowest, h2, ite_true]
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 9 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
    · simp only [highest, lowest, h2, ite_false]
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 10 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
  · simp only [h1, ite_false]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 3 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
theorem takeX_new (t : W) (s : State) (hp : s.pc = 0x61) :
    Does (takeX t) s 134 (if (s.r 0 - wd s.mem (s.r 1 + 136)).ult (s.r 6) then none else some (s.r 0 - s.r 6, st8 s.mem (s.r 1 + 128) (s.r 0 - s.r 6)))
      fun x u => u.r 0 = x.1 ∧ u.mem = x.2 ∧ Keeps [0, 2] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  cases h1 : (r 0 - wd m (r 1 + 136)).ult (r 6)
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, rfl, by rest⟩
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    rfl
theorem takeX_does (t : W) (s : State) (hp : s.pc = 0) :
    Does (takeX t) s 134 (take (t) s.mem (s.r 6) (s.r 7)) fun x u => u.r 0 = x.1 ∧ u.mem = x.2 ∧ Keeps [0, 1, 2] s u := by
  unfold take
  simp only
  by_cases hl : wd s.mem (wd s.mem (t + 8) + 144) ≠ 0 ∧ wd s.mem (wd s.mem (t + 8) + s.r 7) ≠ 0
  · obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at hl ⊢
    have h1 := hl.1; have h2 := hl.2
    rw [ite_eq_left hl]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1, h2]
    exact ⟨rfl, rfl, rfl, by rest⟩
  · rw [ite_eq_right hl]
    refine (takeX_none t s hp hl).does fun a pa ⟨a1, a2, a3⟩ => (takeX_free t a pa).does fun b pb ⟨b1, b2, b3⟩ => ?_
    have D := takeX_new t b pb
    skip
    rw [b3 1 (by decide), b3 6 (by decide), a3 6 (by decide), b1, b2, a1, a2] at D
    obtain ⟨u, g, h⟩ := D
    refine ⟨u, g, ?_⟩
    split at h
    · rename_i x hx
      rw [hx]
      exact ⟨h.1, h.2.1, h.2.2.1, (a3.trans (b3.mono (by decide))).trans (h.2.2.2.mono (by decide))⟩
    · rename_i hx; rw [hx]; exact h

/-- `box-take`. -/
def boxTakeX (t : W) : Code := takeX t
theorem boxTakeX_bytes (t : W) : (boxTakeX t).fits 0 134 = true ∧ ((Ki.Code.ops.find? (·.name = "box-take")).map (·.code)) = some (boxTakeX t).bytes := by
  constructor
  · rfl
  · rw [show (boxTakeX t).bytes = (boxTakeX 0).bytes by simp only [boxTakeX, takeX, Code.bytes, Code.move, List.map, List.map_append]]; decide +kernel
/-- `box-take` on x86-64 does what `take` says: it comes to its end with the cell and with that memory, or stops the program. -/
theorem box_take_x86 (t : W) (s : State) (hp : s.pc = 0) :
    Does (boxTakeX t) s 134 (take (t) s.mem (s.r 6) (s.r 7)) fun x u => u.r 0 = x.1 ∧ u.mem = x.2 ∧ Keeps [0, 1, 2] s u :=
  takeX_does t s hp

/-- The lists made ready. -/
def readyX (t : W) : Code := [
  (0x0, "64488b0c2508000000", fun s => s.load 9 1 (t + 8)),  -- mov rcx,QWORD PTR fs:0x8
  (0x9, "4883b99000000000", fun s => s.cmp 8 (wd s.mem (s.r 1 + 144)) 0),  -- cmp QWORD PTR [rcx+0x90],0x0
  (0x11, "7522", fun s => s.jump 2 0x35 fun a b => a != b),  -- jne 0x35
  (0x13, "ba08030000", fun s => s.keep 5 2 776),  -- mov edx,0x308
  (0x18, "48c784119000000000000000", fun s => s.store8 12 (s.r 1 + s.r 2 + 144) 0),  -- mov QWORD PTR [rcx+rdx*1+0x90],0x0
  (0x24, "4883ea08", fun s => (s.keep 4 2 (s.r 2 - 8)).cmp 0 (s.r 2) 8),  -- sub rdx,0x8
  (0x28, "75ee", fun s => s.jump 2 0x18 fun a b => a != b),  -- jne 0x18
  (0x2a, "48c7819000000001000000", fun s => s.store8 11 (s.r 1 + 144) 1)]  -- mov QWORD PTR [rcx+0x90],0x1

theorem readyX_loop (t : W) : ∀ (j : Nat) (s : State), j < 97 → s.pc = 0x18 → s.r 2 = BitVec.ofNat 64 (8 * (j + 1)) →
    Reach (readyX t) s 0x2a fun u => u.mem = zeros s.mem (s.r 1 + 152) (8 * (j + 1)) ∧ Keeps [2] s u := by
  intro j
  induction j with
  | zero =>
    intro s _ hp h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 3 refine Go.next rfl (by walks [h2]; rfl) ?_
      exact .refl _
    refine ⟨rfl, ?_, by rest⟩
    rw [← zeros_end m (r 1 + 152) (r 1 + 152) 0 (by omega) (by bv_omega), zeros_none]
    simp only [h2]; congr 1; bv_omega
  | succ j ih =>
    intro s hj hp h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h2 ⊢
    have h3 : ¬ BitVec.ofNat 64 (8 * (j + 1 + 1)) = 8 := by bv_omega
    have one : Reach (readyX t) ⟨0x18, r, v, fl, m⟩ 0x18 fun u => u.r 2 = BitVec.ofNat 64 (8 * (j + 1)) ∧ u.r 1 = r 1 ∧ u.mem = st8 m (r 1 + 152 + BitVec.ofNat 64 (8 * (j + 1))) 0 ∧ Keeps [2] ⟨0x18, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [h2, h3]; rfl) ?_
        exact .refl _
      refine ⟨rfl, by simp only [put_same]; bv_omega, rfl, ?_, by rest⟩
      simp only [h2]; congr 1; bv_omega
    refine one.trans fun u pu ⟨u1, u2, u3, u4⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u (by omega) pu u1
    refine ⟨w, g, w1, ?_, u4.trans w3⟩
    rw [w2, u3, u2]
    exact zeros_end m (r 1 + 152) _ (j + 1) (by omega) rfl
theorem readyX_does (t : W) (s : State) (hp : s.pc = 0) :
    Reach (readyX t) s 53 fun u => u.r 1 = wd s.mem (t + 8) ∧ u.mem = ready (wd s.mem (t + 8)) s.mem ∧ Keeps [1, 2] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  unfold ready
  simp only
  by_cases h1 : wd m (wd m (t + 8) + 144) = 0
  · rw [ite_eq_left h1]
    have a : Reach (readyX t) ⟨0, r, v, fl, m⟩ 0x18 fun u => u.r 2 = 776 ∧ u.r 1 = wd m (t + 8) ∧ u.mem = m ∧ Keeps [1, 2] ⟨0, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 4 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, by rest⟩
    refine a.trans fun a pa ⟨a1, a2, a3, a4⟩ => (readyX_loop t 96 a (by omega) pa a1).trans fun b pb ⟨b1, b2⟩ => ?_
    have b3 := b2 1 (by decide)
    rw [a2] at b3
    rw [a3, a2] at b1
    obtain ⟨pc', r', v', fl', m'⟩ := b
    cases pb
    simp only at b1 b3 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [b3]
    exact ⟨rfl, b3, by simp only [b1], (a4.trans (b2.mono (by decide))).trans (by rest)⟩
  · rw [ite_eq_right h1]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, rfl, by rest⟩

/-- The cell in the register a becomes the first of its list. -/
def putX (a : Nat) (h0 h1 : String) : Code := [
  (0x0, "488b1439", fun s => s.load 4 2 (s.r 1 + s.r 7)),  -- mov rdx,QWORD PTR [rcx+rdi*1]
  (0x4, h0, fun s => s.store8 3 (s.r a) (s.r 2)),
  (0x7, h1, fun s => s.store8 4 (s.r 1 + s.r 7) (s.r a))]

theorem putX_does (a : Nat) (h0 h1 : String) (s : State) (hp : s.pc = 0) (hr : a ≠ 2) :
    Reach (putX a h0 h1) s 11 fun u => u.mem = st8 (st8 s.mem (s.r a) (wd s.mem (s.r 1 + s.r 7))) (s.r 1 + s.r 7) (s.r a) ∧ Keeps [2] s u := by
  obtain a2 := hr
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · walk []
  exact ⟨rfl, rfl, by rest⟩

/-- `box-give`. -/
def boxGiveX (t : W) : Code := readyX t ++ ((putX 3 "488913" "48891c39").move 53 ++ [])
theorem boxGiveX_bytes (t : W) : (boxGiveX t).fits 0 64 = true ∧ ((Ki.Code.ops.find? (·.name = "box-give")).map (·.code)) = some (boxGiveX t).bytes := by
  constructor
  · rw [show (boxGiveX t).fits 0 64 = (boxGiveX 0).fits 0 64 by simp only [boxGiveX, readyX, putX, Code.move, List.map, List.map_append, List.cons_append, List.nil_append, Code.fits]]; decide +kernel
  · rw [show (boxGiveX t).bytes = (boxGiveX 0).bytes by simp only [boxGiveX, readyX, putX, Code.bytes, Code.move, List.map, List.map_append]]; decide +kernel
/-- `box-give` on x86-64 does what `give` says. -/
theorem box_give_x86 (t : W) (s : State) (hp : s.pc = 0) :
    Reach (boxGiveX t) s 64 fun u => u.mem = give (t) s.mem (s.r 3) (s.r 7) ∧ Keeps [1, 2] s u := by
  refine ((readyX_does t s hp).left (c := readyX t) rfl).trans fun a pa ⟨a1, a2, a3⟩ => ?_
  refine ((putX_does 3 "488913" "48891c39" { a with pc := 0 } rfl (by decide)).within (a := readyX t) (b := []) (p := 53) rfl rfl rfl pa (by decide)).trans fun b pb ⟨b1, b2⟩ => ?_
  refine ⟨b, .refl _, pb, ?_, (a3.mono (by decide)).trans (Keeps.mono (fun q hq => b2 q hq) (by decide))⟩
  refine b1.trans ?_
  simp only
  rw [a1, a2, a3 3 (by decide), a3 7 (by decide), give_eq]

/-- How long the cell for an array is, and which list it belongs to. -/
def fitX : Code := [
  (0x0, "4885c9", fun s => s.cmp 3 (s.r 1) 0),  -- test rcx,rcx
  (0x3, "7502", fun s => s.jump 2 0x7 fun a b => a != b),  -- jne 0xa
  (0x5, "ffc1", fun s => s.set 2 1 (wide (low (s.r 1) + 1))),  -- inc ecx
  (0x7, "4889ca", fun s => s.keep 3 2 (s.r 1)),  -- mov rdx,rcx
  (0xa, "48c1ea25", fun s => (s.keep 4 2 (s.r 2 >>> 37)).cmp 0 (s.r 2 >>> 37) 0),  -- shr rdx,0x25
  (0xe, "740c", fun s => s.jump 2 0x1c fun a b => a == b),  -- je 0x1f
  (0x10, "bf______00b83c000000cc90", fun s => s.halt),  -- the program stops: exit, with the line
  (0x1c, "480fafcb", fun s => s.set 4 1 (s.r 1 * s.r 3)),  -- imul rcx,rbx
  (0x20, "4883c108", fun s => s.set 4 1 (s.r 1 + 8)),  -- add rcx,0x8
  (0x24, "4881f900040000", fun s => s.cmp 7 (s.r 1) 1024),  -- cmp rcx,0x400
  (0x2b, "7717", fun s => s.jump 2 0x44 fun a b => b.ult a),  -- ja 0x47
  (0x2d, "4883c10f", fun s => s.set 4 1 (s.r 1 + 15)),  -- add rcx,0xf
  (0x31, "4883e1f0", fun s => s.set 4 1 (s.r 1 &&& 0xfffffffffffffff0)),  -- and rcx,0xfffffffffffffff0
  (0x35, "4889ce", fun s => s.keep 3 6 (s.r 1)),  -- mov rsi,rcx
  (0x38, "48d1e9", fun s => (s.keep 3 1 (s.r 1 >>> 1)).cmp 0 (s.r 1 >>> 1) 0),  -- shr rcx,1
  (0x3b, "488db990000000", fun s => s.keep 7 7 (s.r 1 + 144)),  -- lea rdi,[rcx+0x90]
  (0x42, "eb2a", fun s => { s with pc := 0x6e }),  -- jmp 0x71
  (0x44, "48ffc9", fun s => s.set 3 1 (s.r 1 - 1)),  -- dec rcx
  (0x47, "480fbdc9", fun s => s.set 4 1 (BitVec.ofNat 64 (Nat.log2 (s.r 1).toNat))),  -- bsr rcx,rcx
  (0x4b, "ffc1", fun s => s.set 2 1 (wide (low (s.r 1) + 1))),  -- inc ecx
  (0x4d, "83f92b", fun s => s.cmp 3 (wide (low (s.r 1))) 43),  -- cmp ecx,0x2b
  (0x50, "760c", fun s => s.jump 2 0x5e fun a b => !b.ult a),  -- jbe 0x61
  (0x52, "bf______00b83c000000cc90", fun s => s.halt),  -- the program stops: exit, with the line
  (0x5e, "be01000000", fun s => s.keep 5 6 1),  -- mov esi,0x1
  (0x63, "48d3e6", fun s => s.set 3 6 (s.r 6 <<< ((s.r 1).toNat % 64))),  -- shl rsi,cl
  (0x66, "488d3ccd40020000", fun s => s.keep 8 7 (s.r 1 * 8 + 576))]  -- lea rdi,[rcx*8+0x240]

theorem fitX_one (s : State) (hp : s.pc = 0) : Reach fitX s 0x7 fun u => u.r 1 = (if s.r 1 = 0 then 1 else s.r 1) ∧ u.mem = s.mem ∧ Keeps [1] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  by_cases h1 : r 1 = 0
  · simp only [h1, ite_true]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 3 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
  · simp only [h1, ite_false]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
theorem fitX_rest (s : State) (hp : s.pc = 0x7) : Does fitX s 0x6e (fits (s.r 1) (s.r 3)) fun x u => u.r 6 = x.1 ∧ u.r 7 = x.2 ∧ u.mem = s.mem ∧ Keeps [1, 2, 6, 7] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  unfold fits
  simp only
  by_cases h1 : r 1 >>> 37 = 0
  · rw [ite_eq_left h1]
    cases h2 : (1024 : W).ult (r 1 * r 3 + 8)
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · walk [h1, h2]
      exact ⟨rfl, rfl, rfl, rfl, by rest⟩
    · rw [ite_eq_left rfl]
      have hl := log_lt (r 1 * r 3 + 8 - 1)
      generalize hL : Nat.log2 (r 1 * r 3 + 8 - 1).toNat = L at hl ⊢
      have e1 := inc_low L hl
      have e2 := low_small (L + 1) (by omega)
      by_cases h3 : 43 < L + 1
      · have h4 : (43 : W).ult (BitVec.ofNat 64 (L + 1)) = true := (ult_small 43 (L + 1) (by omega) (by omega)).trans (decide_eq_true h3)
        rw [ite_eq_left h3]
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · walk [h1, h2, hL, e1, e2, h4]
        rfl
      · have h4 : (43 : W).ult (BitVec.ofNat 64 (L + 1)) = false := (ult_small 43 (L + 1) (by omega) (by omega)).trans (decide_eq_false h3)
        have e3 := mod_small (L + 1) (by omega)
        rw [ite_eq_right h3]
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · walk [h1, h2, hL, e1, e2, h4, e3]
        exact ⟨rfl, rfl, by simp only [put_same]; bv_omega, rfl, by rest⟩
  · rw [ite_eq_right h1]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    rfl
theorem fitX_does (s : State) (hp : s.pc = 0) : Does (fitX) s 0x6e (fit (s.r 1) (s.r 3)) fun x u => u.r 6 = x.1 ∧ u.r 7 = x.2 ∧ u.mem = s.mem ∧ Keeps [1, 2, 6, 7] s u := by
  refine (fitX_one s hp).does fun a pa ⟨a1, a2, a3⟩ => ?_
  have D := fitX_rest a pa
  rw [a1, a3 3 (by decide), a2, ← fit_eq] at D
  obtain ⟨u, g, h⟩ := D
  refine ⟨u, g, ?_⟩
  split at h
  · rename_i x hx
    try rw [hx]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (a3.mono (by decide)).trans h.2.2.2.2⟩
  · rename_i hx; try rw [hx]
    exact h

/-- `arr-new`. -/
def arrNewX (t : W) : Code := [
  (0x0, "4889c1", fun s => s.keep 3 1 (s.r 0))]  -- mov rcx,rax
    ++ ((fitX).move 3 ++ ((takeX t).move 113 ++ []))
theorem arrNewX_bytes (t : W) : (arrNewX t).fits 0 247 = true ∧ ((Ki.Code.ops.find? (·.name = "arr-new")).map (·.code)) = some (arrNewX t).bytes := by
  constructor
  · rw [show (arrNewX t).fits 0 247 = (arrNewX 0).fits 0 247 by simp only [arrNewX, fitX, takeX, Code.move, List.map, List.map_append, List.cons_append, List.nil_append, Code.fits]]; decide +kernel
  · rw [show (arrNewX t).bytes = (arrNewX 0).bytes by simp only [arrNewX, fitX, takeX, Code.bytes, Code.move, List.map, List.map_append]]; decide +kernel

/-- `arr-new` on x86-64 takes a cell for an array of n elements of s bytes, or stops the program. -/
theorem arr_new_x86 (t : W) (s : State) (hp : s.pc = 0) :
    Does (arrNewX t) s 247 (newArr (t) s.mem (s.r 0) (s.r 3)) fun x u => u.r 0 = x.1 ∧ u.mem = x.2 ∧ Keeps [0, 1, 2, 6, 7] s u := by
  have a : Reach (arrNewX t) s 3 fun u => u.r 1 = s.r 0 ∧ u.mem = s.mem ∧ Keeps [1] s u := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
  unfold newArr
  refine a.does fun a pa ⟨a1, a2, a3⟩ => ?_
  have D := (fitX_does { a with pc := 0 } rfl).within (w := arrNewX t) (p := 3) (p' := 113) rfl rfl rfl pa (by decide) rfl
  simp only [a1, a2, a3 3 (by decide)] at D
  refine D.seq fun x b _ pb ⟨b1, b2, b3, b4⟩ => ?_
  have b4 : Keeps [1, 2, 6, 7] a b := b4
  have E := (takeX_does t { b with pc := 0 } rfl).within (w := arrNewX t) (a := [
  (0x0, "4889c1", fun s => s.keep 3 1 (s.r 0))]  -- mov rcx,rax
    ++ (fitX).move 3) (b := []) (p := 113) (p' := 247) rfl rfl rfl pb (by decide) rfl
  simp only at E b1 b2 b3
  rw [b1, b2, b3] at E
  obtain ⟨u, g, h⟩ := E
  refine ⟨u, g, ?_⟩
  split at h
  · rename_i y hy
    try rw [hy]
    exact ⟨h.1, h.2.1, h.2.2.1, ((a3.mono (by decide)).trans (b4.mono (by decide))).trans (Keeps.mono (fun q hq => h.2.2.2 q hq) (by decide))⟩
  · rename_i hy; try rw [hy]
    exact h

/-- `arr-free`. -/
def arrFreeX (t : W) : Code := [
  (0x0, "4989c0", fun s => s.keep 3 8 (s.r 0)),  -- mov r8,rax
  (0x3, "488b08", fun s => s.load 3 1 (s.r 0))]  -- mov rcx,QWORD PTR [rax]
    ++ ((fitX).move 6 ++ ((readyX t).move 116 ++ ((putX 8 "498910" "4c890439").move 169 ++ [])))
theorem arrFreeX_bytes (t : W) : (arrFreeX t).fits 0 180 = true ∧ ((Ki.Code.ops.find? (·.name = "arr-free")).map (·.code)) = some (arrFreeX t).bytes := by
  constructor
  · rw [show (arrFreeX t).fits 0 180 = (arrFreeX 0).fits 0 180 by simp only [arrFreeX, fitX, readyX, putX, Code.move, List.map, List.map_append, List.cons_append, List.nil_append, Code.fits]]; decide +kernel
  · rw [show (arrFreeX t).bytes = (arrFreeX 0).bytes by simp only [arrFreeX, fitX, readyX, putX, Code.bytes, Code.move, List.map, List.map_append]]; decide +kernel

/-- `arr-free` on x86-64 gives the array back to its list, or stops the program (if the array is longer than any can be). -/
theorem arr_free_x86 (t : W) (s : State) (hp : s.pc = 0) :
    Does (arrFreeX t) s 180 (freeArr (t) s.mem (s.r 0) (s.r 3)) fun m' u => u.mem = m' ∧ Keeps [1, 2, 6, 7, 8] s u := by
  have a : Reach (arrFreeX t) s 6 fun u => u.r 1 = wd s.mem (s.r 0) ∧ u.r 8 = s.r 0 ∧ u.mem = s.mem ∧ Keeps [1, 8] s u := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, by rest⟩
  unfold freeArr
  refine a.does fun a pa ⟨a1, a2, a3, a4⟩ => ?_
  have D := (fitX_does { a with pc := 0 } rfl).within (w := arrFreeX t) (p := 6) (p' := 116) rfl rfl rfl pa (by decide) rfl
  simp only [a1, a3, a4 3 (by decide)] at D
  obtain ⟨b, gb, h⟩ := D
  generalize fit (wd s.mem (s.r 0)) (s.r 3) = o at h ⊢
  cases o with
  | none => exact ⟨b, gb, h⟩
  | some x =>
  obtain ⟨pb, b1, b2, b3, b4⟩ := h
  have b4 : Keeps [1, 2, 6, 7] a b := b4
  try dsimp only at b1 b2 b3
  have k1 := (a4.mono (M := [1, 2, 6, 7, 8]) (by decide)).trans (b4.mono (by decide))
  have E := (readyX_does t { b with pc := 0 } rfl).within (w := arrFreeX t) (a := [
  (0x0, "4989c0", fun s => s.keep 3 8 (s.r 0)),  -- mov r8,rax
  (0x3, "488b08", fun s => s.load 3 1 (s.r 0))]  -- mov rcx,QWORD PTR [rax]
    ++ (fitX).move 6) (b := (putX 8 "498910" "4c890439").move 169 ++ []) (p := 116) (p' := 169) rfl rfl rfl pb (by decide) rfl
  obtain ⟨d, gd, pd, d1, d2, d3⟩ := E
  have d3 : Keeps [1, 2] b d := d3
  try dsimp only at d1 d2
  have F := (putX_does 8 "498910" "4c890439" { d with pc := 0 } rfl (by decide)).within (w := arrFreeX t) (a := [
  (0x0, "4989c0", fun s => s.keep 3 8 (s.r 0)),  -- mov r8,rax
  (0x3, "488b08", fun s => s.load 3 1 (s.r 0))]  -- mov rcx,QWORD PTR [rax]
    ++ ((fitX).move 6 ++ (readyX t).move 116)) (b := []) (p := 169) (p' := 180) rfl rfl rfl pd (by decide) rfl
  obtain ⟨u, g, p, u1, u2⟩ := F
  have u2 : Keeps [2] d u := u2
  refine ⟨u, (gb.trans gd).trans g, p, ?_, (k1.trans (d3.mono (by decide))).trans (u2.mono (by decide))⟩
  refine u1.trans ?_
  simp only
  rw [d1, d2, d3 8 (by decide), d3 7 (by decide), b4 8 (by decide), a2, b2, b3, give_eq]

/-- `arr-fill`. -/
def arrFillX : Code := [
  (0x0, "488b08", fun s => s.load 3 1 (s.r 0)),  -- mov rcx,QWORD PTR [rax]
  (0x3, "4829f1", fun s => (s.keep 3 1 (s.r 1 - s.r 6)).cmp 0 (s.r 1) (s.r 6)),  -- sub rcx,rsi
  (0x6, "7616", fun s => s.jump 2 0x1e fun a b => !b.ult a),  -- jbe 0x1e
  (0x8, "48ffc9", fun s => s.set 3 1 (s.r 1 - 1)),  -- dec rcx
  (0xb, "480fafcb", fun s => s.set 4 1 (s.r 1 * s.r 3)),  -- imul rcx,rbx
  (0xf, "480faff3", fun s => s.set 4 6 (s.r 6 * s.r 3)),  -- imul rsi,rbx
  (0x13, "488d743008", fun s => s.keep 5 6 (s.r 0 + s.r 6 + 8)),  -- lea rsi,[rax+rsi*1+0x8]
  (0x18, "488d3c1e", fun s => s.keep 4 7 (s.r 6 + s.r 3)),  -- lea rdi,[rsi+rbx*1]
  (0x1c, "f3a4", fun s => s.movs 2)]  -- rep movs BYTE PTR [rdi],BYTE PTR [rsi]
theorem arrFillX_bytes : arrFillX.fits 0 30 = true ∧ ((Ki.Code.ops.find? (·.name = "arr-fill")).map (·.code)) = some arrFillX.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `arr-fill` on x86-64 does what `fillArr` says. -/
theorem arr_fill_x86 (s : State) (hp : s.pc = 0) : Reach arrFillX s 30 fun u => u.mem = fillArr s.mem (s.r 0) (s.r 6) (s.r 3) ∧ Keeps [1, 6, 7] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  unfold fillArr
  simp only
  cases h1 : (r 6).ult (wd m (r 0))
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    refine ⟨rfl, ?_, by rest⟩
    simp only [ite_true]
    rw [show wd m (r 0) - r 6 - 1 = wd m (r 0) - 1 - r 6 by bv_omega, show r 0 + r 6 * r 3 + 8 + r 3 = r 0 + r 6 * r 3 + 8 + r 3 from rfl]

end Ki.Vec
