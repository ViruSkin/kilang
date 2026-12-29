import Ki.Code.Walk
/-! The cells of `box` and the arrays of the heap, AArch64: the instructions of `box-take`, `box-give`, `arr-new`, `arr-free` in parts, and that they do what `take`, `give`
and `fit` of `Heap.lean` say. Written by experiment/dotproof/heap.py; what each instruction does stands beside its bytes. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-- A cell; c and l: the registers of its bytes and of its list. t is the register of the thread. -/
def takeA (t : W) (c l : Nat) (h0 h1 h2 h3 : String) : Code := [
  (0x0, "49d03bd5", fun s => s.keep 4 9 t),  -- mrs x9, TPIDR_EL0
  (0x4, "290540f9", fun s => s.load 4 9 (s.r 9 + 8)),  -- ldr x9, [x9, #8]
  (0x8, "2a4940f9", fun s => s.load 4 10 (s.r 9 + 144)),  -- ldr x10, [x9, #144]
  (0xc, "ca0000b4", fun s => s.on 4 0x24 ((s.r 10) == 0)),  -- cbz x10, #24
  (0x10, h0, fun s => s.load 4 0 (s.r 9 + s.r l)),
  (0x14, "800000b4", fun s => s.on 4 0x24 ((s.r 0) == 0)),  -- cbz x0, #16
  (0x18, "0a0040f9", fun s => s.load 4 10 (s.r 0)),  -- ldr x10, [x0]
  (0x1c, h1, fun s => s.store8 4 (s.r 9 + s.r l) (s.r 10)),
  (0x20, "13000014", fun s => { s with pc := 0x6c }),  -- b #76
  (0x24, "204140f9", fun s => s.load 4 0 (s.r 9 + 128)),  -- ldr x0, [x9, #128]
  (0x28, "000100b5", fun s => s.on 4 0x48 ((s.r 0) != 0)),  -- cbnz x0, #32
  (0x2c, "8007c0d2", fun s => s.keep 4 0 0x3c00000000),  -- mov x0, #257698037760
  (0x30, "0a06c0d2", fun s => s.keep 4 10 0x3000000000),  -- mov x10, #206158430208
  (0x34, "2bfd60d3", fun s => s.keep 4 11 (s.r 9 >>> 32)),  -- lsr x11, x9, #32
  (0x38, "6b0000b5", fun s => s.on 4 0x44 ((s.r 11) != 0)),  -- cbnz x11, #12
  (0x3c, "0000a8d2", fun s => s.keep 4 0 0x40000000),  -- mov x0, #1073741824
  (0x40, "0a00a6d2", fun s => s.keep 4 10 0x30000000),  -- mov x10, #805306368
  (0x44, "2a4500f9", fun s => s.store8 4 (s.r 9 + 136) (s.r 10)),  -- str x10, [x9, #136]
  (0x48, "2a4540f9", fun s => s.load 4 10 (s.r 9 + 136)),  -- ldr x10, [x9, #136]
  (0x4c, "0a000acb", fun s => s.keep 4 10 (s.r 0 - (s.r 10))),  -- sub x10, x0, x10
  (0x50, h2, fun s => s.cmp 4 (s.r 10) (s.r c)),
  (0x54, "82000054", fun s => s.jump 4 0x64 fun a b => !a.ult b),  -- b.hs #16
  (0x58, "LLLLLLLLa80b80d2TTTTTTTT", fun s => s.halt),  -- the program stops: exit, with the line
  (0x64, h3, fun s => s.keep 4 0 (s.r 0 - (s.r c))),
  (0x68, "204100f9", fun s => s.store8 4 (s.r 9 + 128) (s.r 0))]  -- str x0, [x9, #128]

/-- No cell in the list, or no lists. -/
theorem takeA_none (t : W) (c l : Nat) (h0 h1 h2 h3 : String) (s : State) (hp : s.pc = 0) (hr : c ≠ 0 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 11 ∧ l ≠ 0 ∧ l ≠ 9 ∧ l ≠ 10 ∧ l ≠ 11) (hl : ¬ (wd s.mem (wd s.mem (t + 8) + 144) ≠ 0 ∧ wd s.mem (wd s.mem (t + 8) + s.r l) ≠ 0)) :
    Reach (takeA t c l h0 h1 h2 h3) s 0x24 fun u => u.r 9 = wd s.mem (t + 8) ∧ u.mem = s.mem ∧ Keeps [0, 9, 10, 11] s u := by
  obtain ⟨c0, c9, c10, c11, l0, l9, l10, l11⟩ := hr
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only at hl ⊢
  by_cases h1 : wd m (wd m (t + 8) + 144) = 0
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 4 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
  · have h2 : wd m (wd m (t + 8) + r l) = 0 := Classical.byContradiction fun h2 => hl ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
/-- The free address, and the lowest one set if this is the first cell. -/
theorem takeA_free (t : W) (c l : Nat) (h0 h1 h2 h3 : String) (s : State) (hp : s.pc = 0x24) :
    Reach (takeA t c l h0 h1 h2 h3) s 0x48 fun u => u.r 0 = (if wd s.mem (s.r 9 + 128) = 0 then highest (s.r 9) else wd s.mem (s.r 9 + 128)) ∧
      u.mem = (if wd s.mem (s.r 9 + 128) = 0 then st8 s.mem (s.r 9 + 136) (lowest (s.r 9)) else s.mem) ∧ Keeps [0, 10, 11] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  by_cases h1 : wd m (r 9 + 128) = 0
  · simp only [h1, ite_true]
    by_cases h2 : r 9 >>> 32 = 0
    · simp only [highest, lowest, h2, ite_true]
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 9 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
    · simp only [highest, lowest, h2, ite_false]
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
  · simp only [h1, ite_false]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
theorem takeA_new (t : W) (c l : Nat) (h0 h1 h2 h3 : String) (s : State) (hp : s.pc = 0x48) (hr : c ≠ 0 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 11 ∧ l ≠ 0 ∧ l ≠ 9 ∧ l ≠ 10 ∧ l ≠ 11) :
    Does (takeA t c l h0 h1 h2 h3) s 108 (if (s.r 0 - wd s.mem (s.r 9 + 136)).ult (s.r c) then none else some (s.r 0 - s.r c, st8 s.mem (s.r 9 + 128) (s.r 0 - s.r c)))
      fun x u => u.r 0 = x.1 ∧ u.mem = x.2 ∧ Keeps [0, 10] s u := by
  obtain ⟨c0, c9, c10, c11, l0, l9, l10, l11⟩ := hr
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  cases h1 : (r 0 - wd m (r 9 + 136)).ult (r c)
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, rfl, by rest⟩
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    rfl
theorem takeA_does (t : W) (c l : Nat) (h0 h1 h2 h3 : String) (s : State) (hp : s.pc = 0) (hr : c ≠ 0 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 11 ∧ l ≠ 0 ∧ l ≠ 9 ∧ l ≠ 10 ∧ l ≠ 11) :
    Does (takeA t c l h0 h1 h2 h3) s 108 (take (t) s.mem (s.r c) (s.r l)) fun x u => u.r 0 = x.1 ∧ u.mem = x.2 ∧ Keeps [0, 9, 10, 11] s u := by
  unfold take
  simp only
  by_cases hl : wd s.mem (wd s.mem (t + 8) + 144) ≠ 0 ∧ wd s.mem (wd s.mem (t + 8) + s.r l) ≠ 0
  · obtain ⟨c0, c9, c10, c11, l0, l9, l10, l11⟩ := hr
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at hl ⊢
    have h1 := hl.1; have h2 := hl.2
    rw [ite_eq_left hl]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1, h2]
    exact ⟨rfl, rfl, rfl, by rest⟩
  · rw [ite_eq_right hl]
    refine (takeA_none t c l h0 h1 h2 h3 s hp hr hl).does fun a pa ⟨a1, a2, a3⟩ => (takeA_free t c l h0 h1 h2 h3 a pa).does fun b pb ⟨b1, b2, b3⟩ => ?_
    have D := takeA_new t c l h0 h1 h2 h3 b pb hr
    obtain ⟨c0, c9, c10, c11, l0, l9, l10, l11⟩ := hr
    rw [b3 9 (by decide), b3 c (by simp [*]), a3 c (by simp [*]), b1, b2, a1, a2] at D
    obtain ⟨u, g, h⟩ := D
    refine ⟨u, g, ?_⟩
    split at h
    · rename_i x hx
      rw [hx]
      exact ⟨h.1, h.2.1, h.2.2.1, (a3.trans (b3.mono (by decide))).trans (h.2.2.2.mono (by decide))⟩
    · rename_i hx; rw [hx]; exact h

/-- `box-take`. -/
def boxTakeA (t : W) : Code := takeA t 2 3 "206963f8" "2a6923f8" "5f0102eb" "000002cb"
theorem boxTakeA_bytes (t : W) : (boxTakeA t).fits 0 108 = true ∧ ((Ki.Code.ops.find? (·.name = "arm box-take")).map (·.code)) = some (boxTakeA t).bytes := by
  constructor
  · rfl
  · rw [show (boxTakeA t).bytes = (boxTakeA 0).bytes by simp only [boxTakeA, takeA, Code.bytes, Code.move, List.map, List.map_append]]; decide +kernel
/-- `box-take` on AArch64 does what `take` says: it comes to its end with the cell and with that memory, or stops the program. -/
theorem box_take_arm (t : W) (s : State) (hp : s.pc = 0) :
    Does (boxTakeA t) s 108 (take (t) s.mem (s.r 2) (s.r 3)) fun x u => u.r 0 = x.1 ∧ u.mem = x.2 ∧ Keeps [0, 9, 10, 11] s u :=
  takeA_does t 2 3 "206963f8" "2a6923f8" "5f0102eb" "000002cb" s hp (by decide)

/-- The lists made ready. -/
def readyA (t : W) : Code := [
  (0x0, "49d03bd5", fun s => s.keep 4 9 t),  -- mrs x9, TPIDR_EL0
  (0x4, "290540f9", fun s => s.load 4 9 (s.r 9 + 8)),  -- ldr x9, [x9, #8]
  (0x8, "2a4940f9", fun s => s.load 4 10 (s.r 9 + 144)),  -- ldr x10, [x9, #144]
  (0xc, "0a0100b5", fun s => s.on 4 0x2c ((s.r 10) != 0)),  -- cbnz x10, #32
  (0x10, "2a410291", fun s => s.keep 4 10 (s.r 9 + 144)),  -- add x10, x9, #144
  (0x14, "2b610e91", fun s => s.keep 4 11 (s.r 9 + 920)),  -- add x11, x9, #920
  (0x18, "5f8d00f8", fun s => (s.store8 0 (s.r 10 + 8) 0).keep 4 10 (s.r 10 + 8)),  -- str xzr, [x10, #8]!
  (0x1c, "5f010beb", fun s => s.cmp 4 (s.r 10) (s.r 11)),  -- cmp x10, x11
  (0x20, "c3ffff54", fun s => s.jump 4 0x18 fun a b => a.ult b),  -- b.lo #-8
  (0x24, "2a0080d2", fun s => s.keep 4 10 1),  -- mov x10, #1
  (0x28, "2a4900f9", fun s => s.store8 4 (s.r 9 + 144) (s.r 10))]  -- str x10, [x9, #144]

theorem readyA_loop (t : W) : ∀ (j : Nat) (s : State), j < 97 → s.pc = 0x18 → (s.r 10).toNat + 8 * (j + 1) = (s.r 11).toNat →
    Reach (readyA t) s 0x24 fun u => u.mem = zeros s.mem (s.r 10 + 8) (8 * (j + 1)) ∧ Keeps [10] s u := by
  intro j
  induction j with
  | zero =>
    intro s _ hp h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h2 ⊢
    have h3 : (r 10 + 8).ult (r 11) = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; bv_omega
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 3 refine Go.next rfl (by walks [h3]; rfl) ?_
      exact .refl _
    refine ⟨rfl, ?_, by rest⟩
    rw [← zeros_begin m (r 10 + 8) _ 0 (by omega) rfl, zeros_none]
  | succ j ih =>
    intro s hj hp h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h2 ⊢
    have h3 : (r 10 + 8).ult (r 11) = true := by simp only [BitVec.ult, decide_eq_true_eq]; bv_omega
    have one : Reach (readyA t) ⟨0x18, r, v, fl, m⟩ 0x18 fun u => u.r 10 = r 10 + 8 ∧ u.r 11 = r 11 ∧ u.mem = st8 m (r 10 + 8) 0 ∧ Keeps [10] ⟨0x18, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [h3]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun u pu ⟨u1, u2, u3, u4⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u (by omega) pu (by rw [u1, u2]; bv_omega)
    refine ⟨w, g, w1, ?_, u4.trans w3⟩
    rw [w2, u3, u1]
    exact zeros_begin m (r 10 + 8) _ (j + 1) (by omega) rfl
theorem readyA_does (t : W) (s : State) (hp : s.pc = 0) (room : (wd s.mem (t + 8)).toNat + 928 < 2 ^ 64) :
    Reach (readyA t) s 44 fun u => u.r 9 = wd s.mem (t + 8) ∧ u.mem = ready (wd s.mem (t + 8)) s.mem ∧ Keeps [9, 10, 11] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  unfold ready
  simp only at room ⊢
  by_cases h1 : wd m (wd m (t + 8) + 144) = 0
  · rw [ite_eq_left h1]
    have a : Reach (readyA t) ⟨0, r, v, fl, m⟩ 0x18 fun u => u.r 10 = wd m (t + 8) + 144 ∧ u.r 11 = wd m (t + 8) + 920 ∧ u.r 9 = wd m (t + 8) ∧ u.mem = m ∧ Keeps [9, 10, 11] ⟨0, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 6 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine a.trans fun a pa ⟨a1, a2, a3, a4, a5⟩ => (readyA_loop t 96 a (by omega) pa (by rw [a1, a2]; bv_omega)).trans fun b pb ⟨b1, b2⟩ => ?_
    have b3 := b2 9 (by decide)
    rw [a3] at b3
    rw [a4, a1, show wd m (t + 8) + 144 + 8 = wd m (t + 8) + 152 by bv_omega] at b1
    obtain ⟨pc', r', v', fl', m'⟩ := b
    cases pb
    simp only at b1 b3 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [b3]
    exact ⟨rfl, b3, by simp only [b1], (a5.trans (b2.mono (by decide))).trans (by rest)⟩
  · rw [ite_eq_right h1]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, rfl, by rest⟩

/-- The cell in the register a becomes the first of its list. -/
def putA (a l : Nat) (h0 h1 h2 : String) : Code := [
  (0x0, h0, fun s => s.load 4 10 (s.r 9 + s.r l)),
  (0x4, h1, fun s => s.store8 4 (s.r a) (s.r 10)),
  (0x8, h2, fun s => s.store8 4 (s.r 9 + s.r l) (s.r a))]

theorem putA_does (a l : Nat) (h0 h1 h2 : String) (s : State) (hp : s.pc = 0) (hr : a ≠ 10 ∧ l ≠ 10) :
    Reach (putA a l h0 h1 h2) s 12 fun u => u.mem = st8 (st8 s.mem (s.r a) (wd s.mem (s.r 9 + s.r l))) (s.r 9 + s.r l) (s.r a) ∧ Keeps [10] s u := by
  obtain ⟨a10, l10⟩ := hr
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · walk []
  exact ⟨rfl, rfl, by rest⟩

/-- `box-give`. -/
def boxGiveA (t : W) : Code := readyA t ++ ((putA 1 3 "2a6963f8" "2a0000f9" "216923f8").move 44 ++ [])
theorem boxGiveA_bytes (t : W) : (boxGiveA t).fits 0 56 = true ∧ ((Ki.Code.ops.find? (·.name = "arm box-give")).map (·.code)) = some (boxGiveA t).bytes := by
  constructor
  · rw [show (boxGiveA t).fits 0 56 = (boxGiveA 0).fits 0 56 by simp only [boxGiveA, readyA, putA, Code.move, List.map, List.map_append, List.cons_append, List.nil_append, Code.fits]]; decide +kernel
  · rw [show (boxGiveA t).bytes = (boxGiveA 0).bytes by simp only [boxGiveA, readyA, putA, Code.bytes, Code.move, List.map, List.map_append]]; decide +kernel
/-- `box-give` on AArch64 does what `give` says. -/
theorem box_give_arm (t : W) (s : State) (hp : s.pc = 0) (room : (wd s.mem (t + 8)).toNat + 928 < 2 ^ 64) :
    Reach (boxGiveA t) s 56 fun u => u.mem = give (t) s.mem (s.r 1) (s.r 3) ∧ Keeps [9, 10, 11] s u := by
  refine ((readyA_does t s hp room).left (c := readyA t) rfl).trans fun a pa ⟨a1, a2, a3⟩ => ?_
  refine ((putA_does 1 3 "2a6963f8" "2a0000f9" "216923f8" { a with pc := 0 } rfl (by decide)).within (a := readyA t) (b := []) (p := 44) rfl rfl rfl pa (by decide)).trans fun b pb ⟨b1, b2⟩ => ?_
  refine ⟨b, .refl _, pb, ?_, (a3.mono (by decide)).trans (Keeps.mono (fun q hq => b2 q hq) (by decide))⟩
  refine b1.trans ?_
  simp only
  rw [a1, a2, a3 1 (by decide), a3 3 (by decide), give_eq]

/-- How long the cell for an array is, and which list it belongs to; e: the register of the bytes of an element. -/
def fitA (e : Nat) (h0 : String) : Code := [
  (0x0, "9f0100f1", fun s => s.cmp 4 (s.r 12) 0),  -- cmp x12, #0
  (0x4, "8c159f9a", fun s => s.keep 4 12 (if s.equal then 0 + 1 else (s.r 12))),  -- csinc x12, x12, xzr, ne
  (0x8, "8dfd65d3", fun s => s.keep 4 13 (s.r 12 >>> 37)),  -- lsr x13, x12, #37
  (0xc, "8d0000b4", fun s => s.on 4 0x1c ((s.r 13) == 0)),  -- cbz x13, #16
  (0x10, "LLLLLLLLa80b80d2TTTTTTTT", fun s => s.halt),  -- the program stops: exit, with the line
  (0x1c, h0, fun s => s.keep 4 12 (s.r 12 * (s.r e))),
  (0x20, "8c210091", fun s => s.keep 4 12 (s.r 12 + 8)),  -- add x12, x12, #8
  (0x24, "9f0110f1", fun s => s.cmp 4 (s.r 12) 1024),  -- cmp x12, #1024
  (0x28, "c8000054", fun s => s.jump 4 0x40 fun a b => b.ult a),  -- b.hi #24
  (0x2c, "8c3d0091", fun s => s.keep 4 12 (s.r 12 + 15)),  -- add x12, x12, #15
  (0x30, "8ded7c92", fun s => s.keep 4 13 (s.r 12 &&& 0xfffffffffffffff0)),  -- and x13, x12, #0xfffffffffffffff0
  (0x34, "aefd41d3", fun s => s.keep 4 14 (s.r 13 >>> 1)),  -- lsr x14, x13, #1
  (0x38, "ce410291", fun s => s.keep 4 14 (s.r 14 + 144)),  -- add x14, x14, #144
  (0x3c, "0e000014", fun s => { s with pc := 0x74 }),  -- b #56
  (0x40, "8c0500d1", fun s => s.keep 4 12 (s.r 12 - 1)),  -- sub x12, x12, #1
  (0x44, "8e11c0da", fun s => s.keep 4 14 (clz (s.r 12))),  -- clz x14, x12
  (0x48, "0f0880d2", fun s => s.keep 4 15 64),  -- mov x15, #64
  (0x4c, "ee010ecb", fun s => s.keep 4 14 (s.r 15 - (s.r 14))),  -- sub x14, x15, x14
  (0x50, "dfad00f1", fun s => s.cmp 4 (s.r 14) 43),  -- cmp x14, #43
  (0x54, "89000054", fun s => s.jump 4 0x64 fun a b => !b.ult a),  -- b.ls #16
  (0x58, "LLLLLLLLa80b80d2TTTTTTTT", fun s => s.halt),  -- the program stops: exit, with the line
  (0x64, "2d0080d2", fun s => s.keep 4 13 1),  -- mov x13, #1
  (0x68, "ad21ce9a", fun s => s.keep 4 13 (s.r 13 <<< ((s.r 14).toNat % 64))),  -- lsl x13, x13, x14
  (0x6c, "cef17dd3", fun s => s.keep 4 14 (s.r 14 <<< 3)),  -- lsl x14, x14, #3
  (0x70, "ce010991", fun s => s.keep 4 14 (s.r 14 + 576))]  -- add x14, x14, #576

theorem fitA_one (e : Nat) (h0 : String) (s : State) (hp : s.pc = 0) : Reach (fitA e h0) s 0x8 fun u => u.r 12 = (if s.r 12 = 0 then 1 else s.r 12) ∧ u.mem = s.mem ∧ Keeps [12] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  by_cases h1 : r 12 = 0
  · simp only [h1, ite_true]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
  · simp only [h1, ite_false]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
theorem fitA_rest (e : Nat) (h0 : String) (s : State) (hp : s.pc = 0x8) (hr : e ≠ 12 ∧ e ≠ 13 ∧ e ≠ 14 ∧ e ≠ 15) : Does (fitA e h0) s 0x74 (fits (s.r 12) (s.r e)) fun x u => u.r 13 = x.1 ∧ u.r 14 = x.2 ∧ u.mem = s.mem ∧ Keeps [12, 13, 14, 15] s u := by
  obtain ⟨n1, n2, n3, n4⟩ := hr
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  unfold fits
  simp only
  by_cases h1 : r 12 >>> 37 = 0
  · rw [ite_eq_left h1]
    cases h2 : (1024 : W).ult (r 12 * r e + 8)
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · walk [h1, h2]
      exact ⟨rfl, rfl, rfl, rfl, by rest⟩
    · rw [ite_eq_left rfl]
      have hl := log_lt (r 12 * r e + 8 - 1)
      have e1 := clz_log (r 12 * r e + 8 - 1) (by simp only [BitVec.ult, decide_eq_true_eq] at h2; bv_omega)
      generalize Nat.log2 (r 12 * r e + 8 - 1).toNat = L at hl e1 ⊢
      by_cases h3 : 43 < L + 1
      · have h4 : (43 : W).ult (BitVec.ofNat 64 (L + 1)) = true := (ult_small 43 (L + 1) (by omega) (by omega)).trans (decide_eq_true h3)
        rw [ite_eq_left h3]
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · walk [h1, h2, e1, h4]
        rfl
      · have h4 : (43 : W).ult (BitVec.ofNat 64 (L + 1)) = false := (ult_small 43 (L + 1) (by omega) (by omega)).trans (decide_eq_false h3)
        have e3 := mod_small (L + 1) (by omega)
        rw [ite_eq_right h3]
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · walk [h1, h2, e1, h4, e3]
        refine ⟨rfl, rfl, ?_, rfl, by rest⟩
        simp only [put_same, BitVec.shiftLeft_eq_mul_twoPow]
        have : BitVec.twoPow 64 3 = 8 := by decide
        rw [this]; bv_omega
  · rw [ite_eq_right h1]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    rfl
theorem fitA_does (e : Nat) (h0 : String) (s : State) (hp : s.pc = 0) (hr : e ≠ 12 ∧ e ≠ 13 ∧ e ≠ 14 ∧ e ≠ 15) : Does (fitA e h0) s 0x74 (fit (s.r 12) (s.r e)) fun x u => u.r 13 = x.1 ∧ u.r 14 = x.2 ∧ u.mem = s.mem ∧ Keeps [12, 13, 14, 15] s u := by
  refine (fitA_one e h0 s hp).does fun a pa ⟨a1, a2, a3⟩ => ?_
  have D := fitA_rest e h0 a pa hr
  rw [a1, a3 e (by simp [hr.1]), a2, ← fit_eq] at D
  obtain ⟨u, g, h⟩ := D
  refine ⟨u, g, ?_⟩
  split at h
  · rename_i x hx
    try rw [hx]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (a3.mono (by decide)).trans h.2.2.2.2⟩
  · rename_i hx; try rw [hx]
    exact h

/-- `arr-new`. -/
def arrNewA (t : W) : Code := [
  (0x0, "ec0300aa", fun s => s.keep 4 12 (s.r 0))]  -- mov x12, x0
    ++ ((fitA 1 "8c7d019b").move 4 ++ ((takeA t 13 14 "20696ef8" "2a692ef8" "5f010deb" "00000dcb").move 120 ++ []))
theorem arrNewA_bytes (t : W) : (arrNewA t).fits 0 228 = true ∧ ((Ki.Code.ops.find? (·.name = "arm arr-new")).map (·.code)) = some (arrNewA t).bytes := by
  constructor
  · rw [show (arrNewA t).fits 0 228 = (arrNewA 0).fits 0 228 by simp only [arrNewA, fitA, takeA, Code.move, List.map, List.map_append, List.cons_append, List.nil_append, Code.fits]]; decide +kernel
  · rw [show (arrNewA t).bytes = (arrNewA 0).bytes by simp only [arrNewA, fitA, takeA, Code.bytes, Code.move, List.map, List.map_append]]; decide +kernel

/-- `arr-new` on AArch64 takes a cell for an array of n elements of s bytes, or stops the program. -/
theorem arr_new_arm (t : W) (s : State) (hp : s.pc = 0) :
    Does (arrNewA t) s 228 (newArr (t) s.mem (s.r 0) (s.r 1)) fun x u => u.r 0 = x.1 ∧ u.mem = x.2 ∧ Keeps [0, 9, 10, 11, 12, 13, 14, 15] s u := by
  have a : Reach (arrNewA t) s 4 fun u => u.r 12 = s.r 0 ∧ u.mem = s.mem ∧ Keeps [12] s u := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
  unfold newArr
  refine a.does fun a pa ⟨a1, a2, a3⟩ => ?_
  have D := (fitA_does 1 "8c7d019b" { a with pc := 0 } rfl (by decide)).within (w := arrNewA t) (p := 4) (p' := 120) rfl rfl rfl pa (by decide) rfl
  simp only [a1, a2, a3 1 (by decide)] at D
  refine D.seq fun x b _ pb ⟨b1, b2, b3, b4⟩ => ?_
  have b4 : Keeps [12, 13, 14, 15] a b := b4
  have E := (takeA_does t 13 14 "20696ef8" "2a692ef8" "5f010deb" "00000dcb" { b with pc := 0 } rfl (by decide)).within (w := arrNewA t) (a := [
  (0x0, "ec0300aa", fun s => s.keep 4 12 (s.r 0))]  -- mov x12, x0
    ++ (fitA 1 "8c7d019b").move 4) (b := []) (p := 120) (p' := 228) rfl rfl rfl pb (by decide) rfl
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
def arrFreeA (t : W) : Code := [
  (0x0, "e40300aa", fun s => s.keep 4 4 (s.r 0)),  -- mov x4, x0
  (0x4, "050040f9", fun s => s.load 4 5 (s.r 0)),  -- ldr x5, [x0]
  (0x8, "ec0305aa", fun s => s.keep 4 12 (s.r 5))]  -- mov x12, x5
    ++ ((fitA 1 "8c7d019b").move 12 ++ ((readyA t).move 128 ++ ((putA 4 14 "2a696ef8" "8a0000f9" "24692ef8").move 172 ++ [])))
theorem arrFreeA_bytes (t : W) : (arrFreeA t).fits 0 184 = true ∧ ((Ki.Code.ops.find? (·.name = "arm arr-free")).map (·.code)) = some (arrFreeA t).bytes := by
  constructor
  · rw [show (arrFreeA t).fits 0 184 = (arrFreeA 0).fits 0 184 by simp only [arrFreeA, fitA, readyA, putA, Code.move, List.map, List.map_append, List.cons_append, List.nil_append, Code.fits]]; decide +kernel
  · rw [show (arrFreeA t).bytes = (arrFreeA 0).bytes by simp only [arrFreeA, fitA, readyA, putA, Code.bytes, Code.move, List.map, List.map_append]]; decide +kernel

/-- `arr-free` on AArch64 gives the array back to its list, or stops the program (if the array is longer than any can be). -/
theorem arr_free_arm (t : W) (s : State) (hp : s.pc = 0) (room : (wd s.mem (t + 8)).toNat + 928 < 2 ^ 64) :
    Does (arrFreeA t) s 184 (freeArr (t) s.mem (s.r 0) (s.r 1)) fun m' u => u.mem = m' ∧ Keeps [4, 5, 9, 10, 11, 12, 13, 14, 15] s u := by
  have a : Reach (arrFreeA t) s 12 fun u => u.r 12 = wd s.mem (s.r 0) ∧ u.r 4 = s.r 0 ∧ u.mem = s.mem ∧ Keeps [4, 5, 12] s u := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 3 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, by rest⟩
  unfold freeArr
  refine a.does fun a pa ⟨a1, a2, a3, a4⟩ => ?_
  have D := (fitA_does 1 "8c7d019b" { a with pc := 0 } rfl (by decide)).within (w := arrFreeA t) (p := 12) (p' := 128) rfl rfl rfl pa (by decide) rfl
  simp only [a1, a3, a4 1 (by decide)] at D
  obtain ⟨b, gb, h⟩ := D
  generalize fit (wd s.mem (s.r 0)) (s.r 1) = o at h ⊢
  cases o with
  | none => exact ⟨b, gb, h⟩
  | some x =>
  obtain ⟨pb, b1, b2, b3, b4⟩ := h
  have b4 : Keeps [12, 13, 14, 15] a b := b4
  try dsimp only at b1 b2 b3
  have k1 := (a4.mono (M := [4, 5, 9, 10, 11, 12, 13, 14, 15]) (by decide)).trans (b4.mono (by decide))
  have E := (readyA_does t { b with pc := 0 } rfl (by simp only; rw [b3]; exact room)).within (w := arrFreeA t) (a := [
  (0x0, "e40300aa", fun s => s.keep 4 4 (s.r 0)),  -- mov x4, x0
  (0x4, "050040f9", fun s => s.load 4 5 (s.r 0)),  -- ldr x5, [x0]
  (0x8, "ec0305aa", fun s => s.keep 4 12 (s.r 5))]  -- mov x12, x5
    ++ (fitA 1 "8c7d019b").move 12) (b := (putA 4 14 "2a696ef8" "8a0000f9" "24692ef8").move 172 ++ []) (p := 128) (p' := 172) rfl rfl rfl pb (by decide) rfl
  obtain ⟨d, gd, pd, d1, d2, d3⟩ := E
  have d3 : Keeps [9, 10, 11] b d := d3
  try dsimp only at d1 d2
  have F := (putA_does 4 14 "2a696ef8" "8a0000f9" "24692ef8" { d with pc := 0 } rfl (by decide)).within (w := arrFreeA t) (a := [
  (0x0, "e40300aa", fun s => s.keep 4 4 (s.r 0)),  -- mov x4, x0
  (0x4, "050040f9", fun s => s.load 4 5 (s.r 0)),  -- ldr x5, [x0]
  (0x8, "ec0305aa", fun s => s.keep 4 12 (s.r 5))]  -- mov x12, x5
    ++ ((fitA 1 "8c7d019b").move 12 ++ (readyA t).move 128)) (b := []) (p := 172) (p' := 184) rfl rfl rfl pd (by decide) rfl
  obtain ⟨u, g, p, u1, u2⟩ := F
  have u2 : Keeps [10] d u := u2
  refine ⟨u, (gb.trans gd).trans g, p, ?_, (k1.trans (d3.mono (by decide))).trans (u2.mono (by decide))⟩
  refine u1.trans ?_
  simp only
  rw [d1, d2, d3 4 (by decide), d3 14 (by decide), b4 4 (by decide), a2, b2, b3, give_eq]

/-- `arr-fill`. -/
def arrFillA : Code := [
  (0x0, "040040f9", fun s => s.load 4 4 (s.r 0)),  -- ldr x4, [x0]
  (0x4, "9f0002eb", fun s => s.cmp 4 (s.r 4) (s.r 2)),  -- cmp x4, x2
  (0x8, "89010054", fun s => s.jump 4 0x38 fun a b => !b.ult a),  -- b.ls #48
  (0xc, "840400d1", fun s => s.keep 4 4 (s.r 4 - 1)),  -- sub x4, x4, #1
  (0x10, "840002cb", fun s => s.keep 4 4 (s.r 4 - (s.r 2))),  -- sub x4, x4, x2
  (0x14, "847c019b", fun s => s.keep 4 4 (s.r 4 * (s.r 1))),  -- mul x4, x4, x1
  (0x18, "4300019b", fun s => s.keep 4 3 (s.r 0 + s.r 2 * s.r 1)),  -- madd x3, x2, x1, x0
  (0x1c, "63200091", fun s => s.keep 4 3 (s.r 3 + 8)),  -- add x3, x3, #8
  (0x20, "6200018b", fun s => s.keep 4 2 (s.r 3 + (s.r 1))),  -- add x2, x3, x1
  (0x24, "a40000b4", fun s => s.on 4 0x38 ((s.r 4) == 0)),  -- cbz x4, #20
  (0x28, "65144038", fun s => (s.keep 0 5 ((s.mem (s.r 3)).setWidth 64)).keep 4 3 (s.r 3 + 1)),  -- ldrb w5, [x3], #1
  (0x2c, "45140038", fun s => (s.store1 0 (s.r 2) ((s.r 5).setWidth 8)).keep 4 2 (s.r 2 + 1)),  -- strb w5, [x2], #1
  (0x30, "840400d1", fun s => s.keep 4 4 (s.r 4 - 1)),  -- sub x4, x4, #1
  (0x34, "fcffff17", fun s => { s with pc := 0x24 })]  -- b #-16
theorem arrFillA_bytes : arrFillA.fits 0 56 = true ∧ ((Ki.Code.ops.find? (·.name = "arm arr-fill")).map (·.code)) = some arrFillA.bytes := ⟨by decide +kernel, by decide +kernel⟩
theorem arrFillA_loop : ∀ (n : Nat) (s : State), s.pc = 0x24 → (s.r 4).toNat = n →
    Reach arrFillA s 56 fun u => u.mem = copyN s.mem (s.r 2) (s.r 3) n ∧ Keeps [2, 3, 4, 5] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    have h1 : r 4 = 0 := BitVec.eq_of_toNat_eq h
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h ⊢
    have h1 : ¬ r 4 = 0 := fun e => by rw [e] at h; simp at h
    have one : Reach arrFillA ⟨0x24, r, v, fl, m⟩ 0x24 fun u => u.r 4 = r 4 - 1 ∧ u.r 2 = r 2 + 1 ∧ u.r 3 = r 3 + 1 ∧ u.mem = st1 m (r 2) (m (r 3)) ∧ Keeps [2, 3, 4, 5] ⟨0x24, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 5 refine Go.next rfl (by walks [h1, low_byte]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun u pu ⟨u1, u2, u3, u4, u5⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [u1]; bv_omega)
    exact ⟨w, g, w1, by rw [w2, u2, u3, u4]; rfl, u5.trans w3⟩
/-- `arr-fill` on AArch64 does what `fillArr` says. -/
theorem arr_fill_arm (s : State) (hp : s.pc = 0) : Reach arrFillA s 56 fun u => u.mem = fillArr s.mem (s.r 0) (s.r 2) (s.r 1) ∧ Keeps [2, 3, 4, 5] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  unfold fillArr
  simp only
  cases h1 : (r 2).ult (wd m (r 0))
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  · have a : Reach arrFillA ⟨0, r, v, fl, m⟩ 0x24 fun u => u.r 4 = (wd m (r 0) - 1 - r 2) * r 1 ∧ u.r 2 = r 0 + r 2 * r 1 + 8 + r 1 ∧ u.r 3 = r 0 + r 2 * r 1 + 8 ∧ u.mem = m ∧ Keeps [2, 3, 4, 5] ⟨0, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 9 refine Go.next rfl (by walks [h1, BitVec.add_comm (r 2 * r 1)]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine a.trans fun u pu ⟨u1, u2, u3, u4, u5⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := arrFillA_loop _ u pu rfl
    exact ⟨w, g, w1, by rw [w2, u1, u2, u3, u4]; rfl, u5.trans w3⟩

end Ki.Vec
