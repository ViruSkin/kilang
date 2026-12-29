import Ki.Code.Writes
import Ki.Code.X86
/-! `print-u64`, `print-i64` and `print-str` on one of the machines: what the kernel is asked to write, and that it is asked again until all is written.
Written by experiment/dotproof/heap.py. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-- How the kernel is called: AArch64. -/
def osA : Os := { nr := 8, fd := 0, adr := 1, len := 2, ans := 0, sp := 31, no := 64, poll := 73, k1 := 5, k2 := 6, down := 16, lost := [0], all := [0, 1, 2, 3, 4, 5, 6, 7, 8, 31], calls := [16, 80, 88, 104, 140, 152, 168, 204], long := 4 }
theorem osA_fine : osA.fine := ⟨by decide, by decide, by decide⟩

/-- `arm print-u64`. -/
def printU64A : Code := [
  (0x0, "ff8300d1", fun s => s.keep 4 31 (s.r 31 - 32)),  -- sub sp, sp, #32
  (0x4, "e27f0091", fun s => s.keep 4 2 (s.r 31 + 31)),  -- add x2, sp, #31
  (0x8, "430180d2", fun s => s.keep 4 3 10),  -- mov x3, #10
  (0xc, "43000039", fun s => s.store1 4 (s.r 2) ((s.r 3).setWidth 8)),  -- strb w3, [x2]
  (0x10, "070080d2", fun s => s.keep 4 7 0),  -- mov x7, #0
  (0x14, "0408c39a", fun s => s.keep 4 4 (s.r 0 / (s.r 3))),  -- udiv x4, x0, x3
  (0x18, "8580039b", fun s => s.keep 4 5 (s.r 0 - (s.r 4) * (s.r 3))),  -- msub x5, x4, x3, x0
  (0x1c, "a5c00091", fun s => s.keep 4 5 (s.r 5 + 48)),  -- add x5, x5, #48
  (0x20, "420400d1", fun s => s.keep 4 2 (s.r 2 - 1)),  -- sub x2, x2, #1
  (0x24, "45000039", fun s => s.store1 4 (s.r 2) ((s.r 5).setWidth 8)),  -- strb w5, [x2]
  (0x28, "e00304aa", fun s => s.keep 4 0 (s.r 4)),  -- mov x0, x4
  (0x2c, "40ffffb5", fun s => s.on 4 0x14 ((s.r 0) != 0)),  -- cbnz x0, #-24
  (0x30, "870000b4", fun s => s.on 4 0x40 ((s.r 7) == 0)),  -- cbz x7, #16
  (0x34, "a50580d2", fun s => s.keep 4 5 45),  -- mov x5, #45
  (0x38, "420400d1", fun s => s.keep 4 2 (s.r 2 - 1)),  -- sub x2, x2, #1
  (0x3c, "45000039", fun s => s.store1 4 (s.r 2) ((s.r 5).setWidth 8)),  -- strb w5, [x2]
  (0x40, "e4830091", fun s => s.keep 4 4 (s.r 31 + 32)),  -- add x4, sp, #32
  (0x44, "840002cb", fun s => s.keep 4 4 (s.r 4 - (s.r 2))),  -- sub x4, x4, x2
  (0x48, "e10302aa", fun s => s.keep 4 1 (s.r 2)),  -- mov x1, x2
  (0x4c, "e20304aa", fun s => s.keep 4 2 (s.r 4)),  -- mov x2, x4
  (0x50, "080880d2", fun s => s.keep 4 8 64),  -- mov x8, #64
  (0x54, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0x58, "010000d4", fun s => s.halt),  -- svc #0
  (0x5c, "1f0000f1", fun s => s.cmp 4 (s.r 0) 0),  -- cmp x0, #0
  (0x60, "6c020054", fun s => s.jump 4 0xac fun a b => b.slt a),  -- b.gt #76
  (0x64, "1f2c00b1", fun s => s.cmp 4 (s.r 0) (0 - 11)),  -- cmn x0, #11
  (0x68, "81020054", fun s => s.jump 4 0xb8 fun a b => a != b),  -- b.ne #80
  (0x6c, "e50301aa", fun s => s.keep 4 5 (s.r 1)),  -- mov x5, x1
  (0x70, "e60302aa", fun s => s.keep 4 6 (s.r 2)),  -- mov x6, x2
  (0x74, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0x78, "8000c0f2", fun s => s.keep 4 0 ((s.r 0 &&& 0xffff0000ffffffff) ||| 0x400000000)),  -- movk x0, #4, lsl #32
  (0x7c, "e00f1ff8", fun s => (s.store8 0 (s.r 31 - 16) (s.r 0)).keep 4 31 (s.r 31 - 16)),  -- str x0, [sp, #-16]!
  (0x80, "e0030091", fun s => s.keep 4 0 (s.r 31)),  -- mov x0, sp
  (0x84, "210080d2", fun s => s.keep 4 1 1),  -- mov x1, #1
  (0x88, "020080d2", fun s => s.keep 4 2 0),  -- mov x2, #0
  (0x8c, "030080d2", fun s => s.keep 4 3 0),  -- mov x3, #0
  (0x90, "040080d2", fun s => s.keep 4 4 0),  -- mov x4, #0
  (0x94, "280980d2", fun s => s.keep 4 8 73),  -- mov x8, #73
  (0x98, "010000d4", fun s => s.halt),  -- svc #0
  (0x9c, "ff430091", fun s => s.keep 4 31 (s.r 31 + 16)),  -- add sp, sp, #16
  (0xa0, "e10305aa", fun s => s.keep 4 1 (s.r 5)),  -- mov x1, x5
  (0xa4, "e20306aa", fun s => s.keep 4 2 (s.r 6)),  -- mov x2, x6
  (0xa8, "eaffff17", fun s => { s with pc := 0x50 }),  -- b #-88
  (0xac, "2100008b", fun s => s.keep 4 1 (s.r 1 + (s.r 0))),  -- add x1, x1, x0
  (0xb0, "420000eb", fun s => (s.keep 4 2 (s.r 2 - (s.r 0))).cmp 0 (s.r 2) (s.r 0)),  -- subs x2, x2, x0
  (0xb4, "e8fcff54", fun s => s.jump 4 0x50 fun a b => b.ult a),  -- b.hi #-100
  (0xb8, "ff830091", fun s => s.keep 4 31 (s.r 31 + 32))]  -- add sp, sp, #32
theorem printU64A_bytes : printU64A.fits 0 188 = true ∧ ((Ki.Code.ops.find? (·.name = "arm print-u64")).map (·.code)) = some printU64A.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-u64` on AArch64: the kernel is asked to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printU64A_asks (s : State) (hp : s.pc = 0) : Reach printU64A s 0x58 fun w => Asks w 8 0 1 2 64 (line ((s.r 0).toNat : Int)) ∧ w.r 31 = s.r 31 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 31 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 6, 7, 8, 31] s w ∧
    w.r 1 = s.r 31 - BitVec.ofNat 64 (line ((s.r 0).toNat : Int)).length ∧ (line ((s.r 0).toNat : Int)).length ≤ 22 := by
  rw [line_unsigned]
  refine number_written (head := 0x14) (out := 0x30) (a := 0) (p := 2) (t := 3) (g := 7) (L := [0, 2, 4, 5]) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · -- before the loop
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 5 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, by show r 31 - 32 + 31 = r 31 - 1; bv_omega, rfl, rfl, rfl, by show st1 m (r 31 - 32 + 31) 10 = _; rw [show r 31 - 32 + 31 = r 31 - 1 by bv_omega], by rest⟩
  · -- one digit
    intro s hp ht
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at ht ⊢
    by_cases h : r 0 / 10 = 0
    · rw [ite_eq_left h]
      have e : r 0 - 0 * 10 = r 0 % 10 := by rw [← h]; exact sub_ten _
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [ht, State.div, lt_ten, quot_ten, rem_ten, divu_ten, lowByte_byte, digit_low, digit_wide, sub_ten, h, e]; rfl) ?_
        exact .refl _
      exact ⟨rfl, h.symm, rfl, rfl, by rest⟩
    · rw [ite_eq_right h]
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [ht, State.div, lt_ten, quot_ten, rem_ten, divu_ten, lowByte_byte, digit_low, digit_wide, sub_ten, h]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, by rest⟩
  · -- the minus, and what the kernel is given
    intro s hp hg
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at hg ⊢
    generalize false = neg at hg ⊢
    cases neg
    · simp only [Bool.false_eq_true, ite_false, ite_true] at hg ⊢
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [hg, low_zero, low_one, one_zero]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
    · simp only [Bool.false_eq_true, ite_false, ite_true] at hg ⊢
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 10 refine Go.next rfl (by walks [hg, low_zero, low_one, one_zero]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- At the end the stack pointer is put back. -/
theorem printU64A_ends (s : State) (hp : s.pc = 0xb8) : Reach printU64A s 188 fun w => w.r 31 = s.r 31 + 32 ∧ w.mem = s.mem ∧ Keeps [31] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem printU64A_turns : Turns printU64A osA 0x58 0x98 0xb8 where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 5 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
    · have h3 := not_eleven h2
      have h4 := h2
      rw [eleven] at h2
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 4 refine Go.next rfl (by walks [h1, h2, h3, h4]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
  room := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h ⊢
    have h1 := no_room h
    have h3 : r 0 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 15 refine Go.next rfl (by walks [h1, h2, h3]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- `print-u64` on AArch64: whatever part the kernel takes each time and however often it has no room, the bytes that it takes are the line for the number, all of it and each once. The stack pointer is where it was, and no memory
is written but the 48 bytes under it. -/
theorem printU64A_writes (s : State) (hp : s.pc = 0) {ks : List Nat} (f : Fits ks (line ((s.r 0).toNat : Int)).length) :
    Says printU64A osA (fun w => w.pc = 188 ∧ w.r 31 = s.r 31 ∧ (∀ q : W, 48 ≤ (q - (s.r 31 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 6, 7, 8, 31] s w) s ks (line ((s.r 0).toNat : Int)) := by
  obtain ⟨u, g, pu, A, u1, u2, u3, u4, u5⟩ := printU64A_asks s hp
  have h := writes_any (ks2 := []) (out := []) (P := fun w => w.pc = 188 ∧ w.r 31 = s.r 31 ∧ (∀ q : W, 48 ≤ (q - (s.r 31 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 6, 7, 8, 31] s w)
    osA_fine printU64A_turns f (by omega) pu A (fun i hi => by rw [show u.r osA.sp = _ from u1]; exact number_far u5 u4 hi) fun w pw w1 w2 w3 => by
      obtain ⟨x, g2, px, x1, x2, x3⟩ := printU64A_ends w pw
      refine .done g2 ⟨px, ?_, fun q hq => ?_, (u3.trans w3).trans (x3.mono (by decide))⟩
      · rw [x1, show w.r 31 = u.r 31 from w1, u1]; exact BitVec.sub_add_cancel _ _
      · have ⟨q1, q2⟩ := under_48 hq
        rw [x2, w2 q (by rw [show u.r osA.sp = _ from u1]; exact q2), u2 q q1]
  rw [List.append_nil, List.append_nil] at h
  exact .after g h

/-- `arm print-i64`. -/
def printI64A : Code := [
  (0x0, "ff8300d1", fun s => s.keep 4 31 (s.r 31 - 32)),  -- sub sp, sp, #32
  (0x4, "e27f0091", fun s => s.keep 4 2 (s.r 31 + 31)),  -- add x2, sp, #31
  (0x8, "430180d2", fun s => s.keep 4 3 10),  -- mov x3, #10
  (0xc, "43000039", fun s => s.store1 4 (s.r 2) ((s.r 3).setWidth 8)),  -- strb w3, [x2]
  (0x10, "070080d2", fun s => s.keep 4 7 0),  -- mov x7, #0
  (0x14, "1f0000f1", fun s => s.cmp 4 (s.r 0) 0),  -- cmp x0, #0
  (0x18, "6a000054", fun s => s.jump 4 0x24 fun a b => !a.slt b),  -- b.ge #12
  (0x1c, "e00300cb", fun s => s.keep 4 0 (0 - (s.r 0))),  -- neg x0, x0
  (0x20, "270080d2", fun s => s.keep 4 7 1),  -- mov x7, #1
  (0x24, "0408c39a", fun s => s.keep 4 4 (s.r 0 / (s.r 3))),  -- udiv x4, x0, x3
  (0x28, "8580039b", fun s => s.keep 4 5 (s.r 0 - (s.r 4) * (s.r 3))),  -- msub x5, x4, x3, x0
  (0x2c, "a5c00091", fun s => s.keep 4 5 (s.r 5 + 48)),  -- add x5, x5, #48
  (0x30, "420400d1", fun s => s.keep 4 2 (s.r 2 - 1)),  -- sub x2, x2, #1
  (0x34, "45000039", fun s => s.store1 4 (s.r 2) ((s.r 5).setWidth 8)),  -- strb w5, [x2]
  (0x38, "e00304aa", fun s => s.keep 4 0 (s.r 4)),  -- mov x0, x4
  (0x3c, "40ffffb5", fun s => s.on 4 0x24 ((s.r 0) != 0)),  -- cbnz x0, #-24
  (0x40, "870000b4", fun s => s.on 4 0x50 ((s.r 7) == 0)),  -- cbz x7, #16
  (0x44, "a50580d2", fun s => s.keep 4 5 45),  -- mov x5, #45
  (0x48, "420400d1", fun s => s.keep 4 2 (s.r 2 - 1)),  -- sub x2, x2, #1
  (0x4c, "45000039", fun s => s.store1 4 (s.r 2) ((s.r 5).setWidth 8)),  -- strb w5, [x2]
  (0x50, "e4830091", fun s => s.keep 4 4 (s.r 31 + 32)),  -- add x4, sp, #32
  (0x54, "840002cb", fun s => s.keep 4 4 (s.r 4 - (s.r 2))),  -- sub x4, x4, x2
  (0x58, "e10302aa", fun s => s.keep 4 1 (s.r 2)),  -- mov x1, x2
  (0x5c, "e20304aa", fun s => s.keep 4 2 (s.r 4)),  -- mov x2, x4
  (0x60, "080880d2", fun s => s.keep 4 8 64),  -- mov x8, #64
  (0x64, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0x68, "010000d4", fun s => s.halt),  -- svc #0
  (0x6c, "1f0000f1", fun s => s.cmp 4 (s.r 0) 0),  -- cmp x0, #0
  (0x70, "6c020054", fun s => s.jump 4 0xbc fun a b => b.slt a),  -- b.gt #76
  (0x74, "1f2c00b1", fun s => s.cmp 4 (s.r 0) (0 - 11)),  -- cmn x0, #11
  (0x78, "81020054", fun s => s.jump 4 0xc8 fun a b => a != b),  -- b.ne #80
  (0x7c, "e50301aa", fun s => s.keep 4 5 (s.r 1)),  -- mov x5, x1
  (0x80, "e60302aa", fun s => s.keep 4 6 (s.r 2)),  -- mov x6, x2
  (0x84, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0x88, "8000c0f2", fun s => s.keep 4 0 ((s.r 0 &&& 0xffff0000ffffffff) ||| 0x400000000)),  -- movk x0, #4, lsl #32
  (0x8c, "e00f1ff8", fun s => (s.store8 0 (s.r 31 - 16) (s.r 0)).keep 4 31 (s.r 31 - 16)),  -- str x0, [sp, #-16]!
  (0x90, "e0030091", fun s => s.keep 4 0 (s.r 31)),  -- mov x0, sp
  (0x94, "210080d2", fun s => s.keep 4 1 1),  -- mov x1, #1
  (0x98, "020080d2", fun s => s.keep 4 2 0),  -- mov x2, #0
  (0x9c, "030080d2", fun s => s.keep 4 3 0),  -- mov x3, #0
  (0xa0, "040080d2", fun s => s.keep 4 4 0),  -- mov x4, #0
  (0xa4, "280980d2", fun s => s.keep 4 8 73),  -- mov x8, #73
  (0xa8, "010000d4", fun s => s.halt),  -- svc #0
  (0xac, "ff430091", fun s => s.keep 4 31 (s.r 31 + 16)),  -- add sp, sp, #16
  (0xb0, "e10305aa", fun s => s.keep 4 1 (s.r 5)),  -- mov x1, x5
  (0xb4, "e20306aa", fun s => s.keep 4 2 (s.r 6)),  -- mov x2, x6
  (0xb8, "eaffff17", fun s => { s with pc := 0x60 }),  -- b #-88
  (0xbc, "2100008b", fun s => s.keep 4 1 (s.r 1 + (s.r 0))),  -- add x1, x1, x0
  (0xc0, "420000eb", fun s => (s.keep 4 2 (s.r 2 - (s.r 0))).cmp 0 (s.r 2) (s.r 0)),  -- subs x2, x2, x0
  (0xc4, "e8fcff54", fun s => s.jump 4 0x60 fun a b => b.ult a),  -- b.hi #-100
  (0xc8, "ff830091", fun s => s.keep 4 31 (s.r 31 + 32))]  -- add sp, sp, #32
theorem printI64A_bytes : printI64A.fits 0 204 = true ∧ ((Ki.Code.ops.find? (·.name = "arm print-i64")).map (·.code)) = some printI64A.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-i64` on AArch64: the kernel is asked to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printI64A_asks (s : State) (hp : s.pc = 0) : Reach printI64A s 0x68 fun w => Asks w 8 0 1 2 64 (line (s.r 0).toInt) ∧ w.r 31 = s.r 31 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 31 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 6, 7, 8, 31] s w ∧
    w.r 1 = s.r 31 - BitVec.ofNat 64 (line (s.r 0).toInt).length ∧ (line (s.r 0).toInt).length ≤ 22 := by
  rw [line_signed]
  refine number_written (head := 0x24) (out := 0x40) (a := 0) (p := 2) (t := 3) (g := 7) (L := [0, 2, 4, 5]) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · -- before the loop
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only
    cases h : (r 0).slt 0
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [h]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, by show r 31 - 32 + 31 = r 31 - 1; bv_omega, rfl, rfl, rfl, by show st1 m (r 31 - 32 + 31) 10 = _; rw [show r 31 - 32 + 31 = r 31 - 1 by bv_omega], by rest⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 9 refine Go.next rfl (by walks [h]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, by show r 31 - 32 + 31 = r 31 - 1; bv_omega, rfl, rfl, rfl, by show st1 m (r 31 - 32 + 31) 10 = _; rw [show r 31 - 32 + 31 = r 31 - 1 by bv_omega], by rest⟩
  · -- one digit
    intro s hp ht
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at ht ⊢
    by_cases h : r 0 / 10 = 0
    · rw [ite_eq_left h]
      have e : r 0 - 0 * 10 = r 0 % 10 := by rw [← h]; exact sub_ten _
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [ht, State.div, lt_ten, quot_ten, rem_ten, divu_ten, lowByte_byte, digit_low, digit_wide, sub_ten, h, e]; rfl) ?_
        exact .refl _
      exact ⟨rfl, h.symm, rfl, rfl, by rest⟩
    · rw [ite_eq_right h]
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [ht, State.div, lt_ten, quot_ten, rem_ten, divu_ten, lowByte_byte, digit_low, digit_wide, sub_ten, h]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, by rest⟩
  · -- the minus, and what the kernel is given
    intro s hp hg
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at hg ⊢
    generalize (s.r 0).slt 0 = neg at hg ⊢
    cases neg
    · simp only [Bool.false_eq_true, ite_false, ite_true] at hg ⊢
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [hg, low_zero, low_one, one_zero]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
    · simp only [Bool.false_eq_true, ite_false, ite_true] at hg ⊢
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 10 refine Go.next rfl (by walks [hg, low_zero, low_one, one_zero]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- At the end the stack pointer is put back. -/
theorem printI64A_ends (s : State) (hp : s.pc = 0xc8) : Reach printI64A s 204 fun w => w.r 31 = s.r 31 + 32 ∧ w.mem = s.mem ∧ Keeps [31] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem printI64A_turns : Turns printI64A osA 0x68 0xa8 0xc8 where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 5 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
    · have h3 := not_eleven h2
      have h4 := h2
      rw [eleven] at h2
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 4 refine Go.next rfl (by walks [h1, h2, h3, h4]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
  room := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h ⊢
    have h1 := no_room h
    have h3 : r 0 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 15 refine Go.next rfl (by walks [h1, h2, h3]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- `print-i64` on AArch64: whatever part the kernel takes each time and however often it has no room, the bytes that it takes are the line for the number, all of it and each once. The stack pointer is where it was, and no memory
is written but the 48 bytes under it. -/
theorem printI64A_writes (s : State) (hp : s.pc = 0) {ks : List Nat} (f : Fits ks (line (s.r 0).toInt).length) :
    Says printI64A osA (fun w => w.pc = 204 ∧ w.r 31 = s.r 31 ∧ (∀ q : W, 48 ≤ (q - (s.r 31 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 6, 7, 8, 31] s w) s ks (line (s.r 0).toInt) := by
  obtain ⟨u, g, pu, A, u1, u2, u3, u4, u5⟩ := printI64A_asks s hp
  have h := writes_any (ks2 := []) (out := []) (P := fun w => w.pc = 204 ∧ w.r 31 = s.r 31 ∧ (∀ q : W, 48 ≤ (q - (s.r 31 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 6, 7, 8, 31] s w)
    osA_fine printI64A_turns f (by omega) pu A (fun i hi => by rw [show u.r osA.sp = _ from u1]; exact number_far u5 u4 hi) fun w pw w1 w2 w3 => by
      obtain ⟨x, g2, px, x1, x2, x3⟩ := printI64A_ends w pw
      refine .done g2 ⟨px, ?_, fun q hq => ?_, (u3.trans w3).trans (x3.mono (by decide))⟩
      · rw [x1, show w.r 31 = u.r 31 from w1, u1]; exact BitVec.sub_add_cancel _ _
      · have ⟨q1, q2⟩ := under_48 hq
        rw [x2, w2 q (by rw [show u.r osA.sp = _ from u1]; exact q2), u2 q q1]
  rw [List.append_nil, List.append_nil] at h
  exact .after g h

/-- `arm print-str`. -/
def printStrA : Code := [
  (0x0, "020040f9", fun s => s.load 4 2 (s.r 0)),  -- ldr x2, [x0]
  (0x4, "01200091", fun s => s.keep 4 1 (s.r 0 + 8)),  -- add x1, x0, #8
  (0x8, "080880d2", fun s => s.keep 4 8 64),  -- mov x8, #64
  (0xc, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0x10, "010000d4", fun s => s.halt),  -- svc #0
  (0x14, "1f0000f1", fun s => s.cmp 4 (s.r 0) 0),  -- cmp x0, #0
  (0x18, "6c020054", fun s => s.jump 4 0x64 fun a b => b.slt a),  -- b.gt #76
  (0x1c, "1f2c00b1", fun s => s.cmp 4 (s.r 0) (0 - 11)),  -- cmn x0, #11
  (0x20, "81020054", fun s => s.jump 4 0x70 fun a b => a != b),  -- b.ne #80
  (0x24, "e50301aa", fun s => s.keep 4 5 (s.r 1)),  -- mov x5, x1
  (0x28, "e60302aa", fun s => s.keep 4 6 (s.r 2)),  -- mov x6, x2
  (0x2c, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0x30, "8000c0f2", fun s => s.keep 4 0 ((s.r 0 &&& 0xffff0000ffffffff) ||| 0x400000000)),  -- movk x0, #4, lsl #32
  (0x34, "e00f1ff8", fun s => (s.store8 0 (s.r 31 - 16) (s.r 0)).keep 4 31 (s.r 31 - 16)),  -- str x0, [sp, #-16]!
  (0x38, "e0030091", fun s => s.keep 4 0 (s.r 31)),  -- mov x0, sp
  (0x3c, "210080d2", fun s => s.keep 4 1 1),  -- mov x1, #1
  (0x40, "020080d2", fun s => s.keep 4 2 0),  -- mov x2, #0
  (0x44, "030080d2", fun s => s.keep 4 3 0),  -- mov x3, #0
  (0x48, "040080d2", fun s => s.keep 4 4 0),  -- mov x4, #0
  (0x4c, "280980d2", fun s => s.keep 4 8 73),  -- mov x8, #73
  (0x50, "010000d4", fun s => s.halt),  -- svc #0
  (0x54, "ff430091", fun s => s.keep 4 31 (s.r 31 + 16)),  -- add sp, sp, #16
  (0x58, "e10305aa", fun s => s.keep 4 1 (s.r 5)),  -- mov x1, x5
  (0x5c, "e20306aa", fun s => s.keep 4 2 (s.r 6)),  -- mov x2, x6
  (0x60, "eaffff17", fun s => { s with pc := 0x8 }),  -- b #-88
  (0x64, "2100008b", fun s => s.keep 4 1 (s.r 1 + (s.r 0))),  -- add x1, x1, x0
  (0x68, "420000eb", fun s => (s.keep 4 2 (s.r 2 - (s.r 0))).cmp 0 (s.r 2) (s.r 0)),  -- subs x2, x2, x0
  (0x6c, "e8fcff54", fun s => s.jump 4 0x8 fun a b => b.ult a),  -- b.hi #-100
  (0x70, "ff4300d1", fun s => s.keep 4 31 (s.r 31 - 16)),  -- sub sp, sp, #16
  (0x74, "430180d2", fun s => s.keep 4 3 10),  -- mov x3, #10
  (0x78, "e3030039", fun s => s.store1 4 (s.r 31) ((s.r 3).setWidth 8)),  -- strb w3, [sp]
  (0x7c, "e1030091", fun s => s.keep 4 1 (s.r 31)),  -- mov x1, sp
  (0x80, "220080d2", fun s => s.keep 4 2 1),  -- mov x2, #1
  (0x84, "080880d2", fun s => s.keep 4 8 64),  -- mov x8, #64
  (0x88, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0x8c, "010000d4", fun s => s.halt),  -- svc #0
  (0x90, "1f0000f1", fun s => s.cmp 4 (s.r 0) 0),  -- cmp x0, #0
  (0x94, "6c020054", fun s => s.jump 4 0xe0 fun a b => b.slt a),  -- b.gt #76
  (0x98, "1f2c00b1", fun s => s.cmp 4 (s.r 0) (0 - 11)),  -- cmn x0, #11
  (0x9c, "81020054", fun s => s.jump 4 0xec fun a b => a != b),  -- b.ne #80
  (0xa0, "e50301aa", fun s => s.keep 4 5 (s.r 1)),  -- mov x5, x1
  (0xa4, "e60302aa", fun s => s.keep 4 6 (s.r 2)),  -- mov x6, x2
  (0xa8, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0xac, "8000c0f2", fun s => s.keep 4 0 ((s.r 0 &&& 0xffff0000ffffffff) ||| 0x400000000)),  -- movk x0, #4, lsl #32
  (0xb0, "e00f1ff8", fun s => (s.store8 0 (s.r 31 - 16) (s.r 0)).keep 4 31 (s.r 31 - 16)),  -- str x0, [sp, #-16]!
  (0xb4, "e0030091", fun s => s.keep 4 0 (s.r 31)),  -- mov x0, sp
  (0xb8, "210080d2", fun s => s.keep 4 1 1),  -- mov x1, #1
  (0xbc, "020080d2", fun s => s.keep 4 2 0),  -- mov x2, #0
  (0xc0, "030080d2", fun s => s.keep 4 3 0),  -- mov x3, #0
  (0xc4, "040080d2", fun s => s.keep 4 4 0),  -- mov x4, #0
  (0xc8, "280980d2", fun s => s.keep 4 8 73),  -- mov x8, #73
  (0xcc, "010000d4", fun s => s.halt),  -- svc #0
  (0xd0, "ff430091", fun s => s.keep 4 31 (s.r 31 + 16)),  -- add sp, sp, #16
  (0xd4, "e10305aa", fun s => s.keep 4 1 (s.r 5)),  -- mov x1, x5
  (0xd8, "e20306aa", fun s => s.keep 4 2 (s.r 6)),  -- mov x2, x6
  (0xdc, "eaffff17", fun s => { s with pc := 0x84 }),  -- b #-88
  (0xe0, "2100008b", fun s => s.keep 4 1 (s.r 1 + (s.r 0))),  -- add x1, x1, x0
  (0xe4, "420000eb", fun s => (s.keep 4 2 (s.r 2 - (s.r 0))).cmp 0 (s.r 2) (s.r 0)),  -- subs x2, x2, x0
  (0xe8, "e8fcff54", fun s => s.jump 4 0x84 fun a b => b.ult a),  -- b.hi #-100
  (0xec, "ff430091", fun s => s.keep 4 31 (s.r 31 + 16))]  -- add sp, sp, #16
theorem printStrA_bytes : printStrA.fits 0 240 = true ∧ ((Ki.Code.ops.find? (·.name = "arm print-str")).map (·.code)) = some printStrA.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-str` on AArch64: the kernel is asked to write the bytes of the string, -/
theorem printStrA_asks (s : State) (hp : s.pc = 0) (text : List (BitVec 8)) (h : Holds s.mem (s.r 0 + 8) text) (hl : (wd s.mem (s.r 0)).toNat = text.length) :
    Reach printStrA s 0x10 fun w => Asks w 8 0 1 2 64 text ∧ w.mem = s.mem ∧ Keeps [0, 1, 2, 3, 4, 5, 6, 7, 8] s w ∧ w.r 1 = s.r 0 + 8 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 4 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, hl, h⟩, rfl, by rest, rfl⟩
/-- and then the end of the line. -/
theorem printStrA_line (s : State) (hp : s.pc = 0x70) : Reach printStrA s 0x8c fun w => Asks w 8 0 1 2 64 [10] ∧ w.r 31 = s.r 31 - 16 ∧
    (∀ q : W, q ≠ s.r 31 - 16 → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 6, 7, 8, 31] s w ∧ w.r 1 = s.r 31 - 16 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 7 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, rfl, one_byte _ _ _⟩, rfl, fun q hq => by simp only [st1]; rw [ite_eq_right hq], by rest, rfl⟩
theorem printStrA_ends (s : State) (hp : s.pc = 0xec) : Reach printStrA s 240 fun w => w.r 31 = s.r 31 + 16 ∧ w.mem = s.mem ∧ Keeps [31] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem printStrA_turns : Turns printStrA osA 0x10 0x50 0x70 where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 5 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
    · have h3 := not_eleven h2
      have h4 := h2
      rw [eleven] at h2
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 4 refine Go.next rfl (by walks [h1, h2, h3, h4]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
  room := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h ⊢
    have h1 := no_room h
    have h3 : r 0 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 15 refine Go.next rfl (by walks [h1, h2, h3]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
theorem printStrA_turns1 : Turns printStrA osA 0x8c 0xcc 0xec where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 5 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
    · have h3 := not_eleven h2
      have h4 := h2
      rw [eleven] at h2
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 4 refine Go.next rfl (by walks [h1, h2, h3, h4]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
  room := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA] at h ⊢
    have h1 := no_room h
    have h3 : r 0 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 15 refine Go.next rfl (by walks [h1, h2, h3]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osA]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- `print-str` on AArch64: the bytes that the kernel takes are the string and the end of the line, whatever part it takes each time and however often it has no room. -/
theorem printStrA_writes (s : State) (hp : s.pc = 0) (text : List (BitVec 8)) (h : Holds s.mem (s.r 0 + 8) text) (hl : (wd s.mem (s.r 0)).toNat = text.length) (hb : text.length < 2 ^ 62)
    (far : ∀ i < text.length, 16 ≤ (s.r 0 + 8 + BitVec.ofNat 64 i - (s.r 31 - 16)).toNat) {ks ks2 : List Nat} (f : Fits ks text.length) (f2 : Fits ks2 1) :
    Says printStrA osA (fun w => w.pc = 240 ∧ w.r 31 = s.r 31 ∧ (∀ q : W, 32 ≤ (q - (s.r 31 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 6, 7, 8, 31] s w) s (ks ++ ks2) (text ++ [10]) := by
  obtain ⟨u, g, pu, A, u1, u2, u3⟩ := printStrA_asks s hp text h hl
  have sp1 : u.r 31 = s.r 31 := u2 31 (by decide)
  refine .after g (writes_any osA_fine printStrA_turns f hb pu A (fun i hi => by rw [show u.r osA.sp = _ from sp1, show u.r osA.adr = _ from u3]; exact far i hi) fun w pw w1 w2 w3 => ?_)
  obtain ⟨x, g2, px, B, x1, x2, x3, x4⟩ := printStrA_line w pw
  have w1 : w.r 31 = s.r 31 := w1.trans sp1
  rw [w1] at x1 x2 x4
  rw [show u.r osA.sp = _ from sp1] at w2
  have e := writes_any (ks2 := []) (out := []) (P := fun w => w.pc = 240 ∧ w.r 31 = s.r 31 ∧ (∀ q : W, 32 ≤ (q - (s.r 31 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 6, 7, 8, 31] s w)
    osA_fine printStrA_turns1 (text := [10]) f2 (by decide) px B (fun i hi => by rw [show x.r osA.sp = _ from x1, show x.r osA.adr = _ from x4]; exact line_far _ i hi) fun y py y1 y2 y3 => by
      obtain ⟨z, g3, pz, z1, z2, z3⟩ := printStrA_ends y py
      refine .done g3 ⟨pz, ?_, fun q hq => ?_, ((((u2.mono (by decide)).trans w3).trans x3).trans y3).trans (z3.mono (by decide))⟩
      · rw [z1, show y.r 31 = x.r 31 from y1, x1]; exact BitVec.sub_add_cancel _ _
      · have ⟨q1, q2, q3⟩ := under_32 hq
        rw [z2, y2 q (by rw [show x.r osA.sp = _ from x1]; exact q3), x2 q q2, w2 q q1, u1]
  rw [List.append_nil, List.append_nil] at e
  exact .after g2 e

end Ki.Vec
