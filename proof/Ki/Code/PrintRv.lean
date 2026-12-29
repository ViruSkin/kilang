import Ki.Code.Writes
import Ki.Code.X86
/-! `print-u64`, `print-i64` and `print-str` on one of the machines: what the kernel is asked to write, and that it is asked again until all is written.
Written by experiment/dotproof/heap.py. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-- How the kernel is called: RISC-V. -/
def osR : Os := { nr := 17, fd := 10, adr := 11, len := 12, ans := 10, sp := 2, no := 64, poll := 73, k1 := 5, k2 := 6, down := 16, lost := [10], all := [2, 5, 6, 10, 11, 12, 13, 14, 15, 17], calls := [16, 84, 96, 148, 152, 164, 216], long := 4 }
theorem osR_fine : osR.fine := ⟨by decide, by decide, by decide⟩

/-- `rv print-u64`. -/
def printU64R : Code := [
  (0x0, "130101fe", fun s => s.keep 4 2 (s.r 2 - 32)),  -- addi sp, sp, -32
  (0x4, "1306f101", fun s => s.keep 4 12 (s.r 2 + 31)),  -- addi a2, sp, 31
  (0x8, "9306a000", fun s => s.keep 4 13 10),  -- li a3, 10
  (0xc, "2300d600", fun s => s.store1 4 (s.r 12) ((s.r 13).setWidth 8)),  -- sb a3, 0(a2)
  (0x10, "93080000", fun s => s.keep 4 17 0),  -- li a7, 0
  (0x14, "b377d502", fun s => s.keep 4 15 (s.r 10 % (s.r 13))),  -- remu a5, a0, a3
  (0x18, "3355d502", fun s => s.keep 4 10 (divu (s.r 10) (s.r 13))),  -- divu a0, a0, a3
  (0x1c, "93870703", fun s => s.keep 4 15 (s.r 15 + 48)),  -- addi a5, a5, 48
  (0x20, "1306f6ff", fun s => s.keep 4 12 (s.r 12 - 1)),  -- addi a2, a2, -1
  (0x24, "2300f600", fun s => s.store1 4 (s.r 12) ((s.r 15).setWidth 8)),  -- sb a5, 0(a2)
  (0x28, "e31605fe", fun s => s.on 4 0x14 ((s.r 10) != 0)),  -- bnez a0, -20
  (0x2c, "63880800", fun s => s.on 4 0x3c ((s.r 17) == 0)),  -- beqz a7, 16
  (0x30, "9307d002", fun s => s.keep 4 15 45),  -- li a5, 45
  (0x34, "1306f6ff", fun s => s.keep 4 12 (s.r 12 - 1)),  -- addi a2, a2, -1
  (0x38, "2300f600", fun s => s.store1 4 (s.r 12) ((s.r 15).setWidth 8)),  -- sb a5, 0(a2)
  (0x3c, "13070102", fun s => s.keep 4 14 (s.r 2 + 32)),  -- addi a4, sp, 32
  (0x40, "3307c740", fun s => s.keep 4 14 (s.r 14 - (s.r 12))),  -- sub a4, a4, a2
  (0x44, "93050600", fun s => s.keep 4 11 (s.r 12)),  -- mv a1, a2
  (0x48, "13060700", fun s => s.keep 4 12 (s.r 14)),  -- mv a2, a4
  (0x4c, "93080004", fun s => s.keep 4 17 64),  -- li a7, 64
  (0x50, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0x54, "73000000", fun s => s.halt),  -- ecall
  (0x58, "634aa004", fun s => s.on 4 0xac ((0 : W).slt (s.r 10))),  -- bgtz a0, 84
  (0x5c, "1305b500", fun s => s.keep 4 10 (s.r 10 + 11)),  -- addi a0, a0, 11
  (0x60, "631e0504", fun s => s.on 4 0xbc ((s.r 10) != 0)),  -- bnez a0, 92
  (0x64, "93820500", fun s => s.keep 4 5 (s.r 11)),  -- mv t0, a1
  (0x68, "13030600", fun s => s.keep 4 6 (s.r 12)),  -- mv t1, a2
  (0x6c, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0x70, "13152502", fun s => s.keep 4 10 (s.r 10 <<< 34)),  -- slli a0, a0, 34
  (0x74, "13051500", fun s => s.keep 4 10 (s.r 10 + 1)),  -- addi a0, a0, 1
  (0x78, "130101ff", fun s => s.keep 4 2 (s.r 2 - 16)),  -- addi sp, sp, -16
  (0x7c, "2330a100", fun s => s.store8 4 (s.r 2) (s.r 10)),  -- sd a0, 0(sp)
  (0x80, "13050100", fun s => s.keep 4 10 (s.r 2)),  -- mv a0, sp
  (0x84, "93051000", fun s => s.keep 4 11 1),  -- li a1, 1
  (0x88, "13060000", fun s => s.keep 4 12 0),  -- li a2, 0
  (0x8c, "93060000", fun s => s.keep 4 13 0),  -- li a3, 0
  (0x90, "13070000", fun s => s.keep 4 14 0),  -- li a4, 0
  (0x94, "93089004", fun s => s.keep 4 17 73),  -- li a7, 73
  (0x98, "73000000", fun s => s.halt),  -- ecall
  (0x9c, "13010101", fun s => s.keep 4 2 (s.r 2 + 16)),  -- addi sp, sp, 16
  (0xa0, "93850200", fun s => s.keep 4 11 (s.r 5)),  -- mv a1, t0
  (0xa4, "13060300", fun s => s.keep 4 12 (s.r 6)),  -- mv a2, t1
  (0xa8, "6ff05ffa", fun s => { s with pc := 0x4c }),  -- j -92
  (0xac, "b385a500", fun s => s.keep 4 11 (s.r 11 + (s.r 10))),  -- add a1, a1, a0
  (0xb0, "6376c500", fun s => s.on 4 0xbc (!(s.r 10).ult (s.r 12))),  -- bgeu a0, a2, 12
  (0xb4, "3306a640", fun s => s.keep 4 12 (s.r 12 - (s.r 10))),  -- sub a2, a2, a0
  (0xb8, "6ff05ff9", fun s => { s with pc := 0x4c }),  -- j -108
  (0xbc, "13010102", fun s => s.keep 4 2 (s.r 2 + 32))]  -- addi sp, sp, 32
theorem printU64R_bytes : printU64R.fits 0 192 = true ∧ ((Ki.Code.ops.find? (·.name = "rv print-u64")).map (·.code)) = some printU64R.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-u64` on RISC-V: the kernel is asked to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printU64R_asks (s : State) (hp : s.pc = 0) : Reach printU64R s 0x54 fun w => Asks w 17 10 11 12 64 (line ((s.r 10).toNat : Int)) ∧ w.r 2 = s.r 2 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 2 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [2, 5, 6, 10, 11, 12, 13, 14, 15, 17] s w ∧
    w.r 11 = s.r 2 - BitVec.ofNat 64 (line ((s.r 10).toNat : Int)).length ∧ (line ((s.r 10).toNat : Int)).length ≤ 22 := by
  rw [line_unsigned]
  refine number_written (head := 0x14) (out := 0x2c) (a := 10) (p := 12) (t := 13) (g := 17) (L := [10, 12, 15]) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · -- before the loop
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 5 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, by show r 2 - 32 + 31 = r 2 - 1; bv_omega, rfl, rfl, rfl, by show st1 m (r 2 - 32 + 31) 10 = _; rw [show r 2 - 32 + 31 = r 2 - 1 by bv_omega], by rest⟩
  · -- one digit
    intro s hp ht
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at ht ⊢
    by_cases h : r 10 / 10 = 0
    · rw [ite_eq_left h]
      have e : r 10 - 0 * 10 = r 10 % 10 := by rw [← h]; exact sub_ten _
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 6 refine Go.next rfl (by walks [ht, State.div, lt_ten, quot_ten, rem_ten, divu_ten, lowByte_byte, digit_low, digit_wide, sub_ten, h, e]; rfl) ?_
        exact .refl _
      exact ⟨rfl, h.symm, rfl, rfl, by rest⟩
    · rw [ite_eq_right h]
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 6 refine Go.next rfl (by walks [ht, State.div, lt_ten, quot_ten, rem_ten, divu_ten, lowByte_byte, digit_low, digit_wide, sub_ten, h]; rfl) ?_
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
theorem printU64R_ends (s : State) (hp : s.pc = 0xbc) : Reach printU64R s 192 fun w => w.r 2 = s.r 2 + 32 ∧ w.mem = s.mem ∧ Keeps [2] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem printU64R_turns : Turns printU64R osR 0x54 0x98 0xbc where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
    · have h3 := not_eleven h2
      have h4 := h2
      rw [eleven] at h2
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [h1, h2, h3, h4]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
  room := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h ⊢
    have h1 := no_room h
    have h3 : r 10 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 16 refine Go.next rfl (by walks [h1, h3, one34]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- `print-u64` on RISC-V: whatever part the kernel takes each time and however often it has no room, the bytes that it takes are the line for the number, all of it and each once. The stack pointer is where it was, and no memory
is written but the 48 bytes under it. -/
theorem printU64R_writes (s : State) (hp : s.pc = 0) {ks : List Nat} (f : Fits ks (line ((s.r 10).toNat : Int)).length) :
    Says printU64R osR (fun w => w.pc = 192 ∧ w.r 2 = s.r 2 ∧ (∀ q : W, 48 ≤ (q - (s.r 2 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [2, 5, 6, 10, 11, 12, 13, 14, 15, 17] s w) s ks (line ((s.r 10).toNat : Int)) := by
  obtain ⟨u, g, pu, A, u1, u2, u3, u4, u5⟩ := printU64R_asks s hp
  have h := writes_any (ks2 := []) (out := []) (P := fun w => w.pc = 192 ∧ w.r 2 = s.r 2 ∧ (∀ q : W, 48 ≤ (q - (s.r 2 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [2, 5, 6, 10, 11, 12, 13, 14, 15, 17] s w)
    osR_fine printU64R_turns f (by omega) pu A (fun i hi => by rw [show u.r osR.sp = _ from u1]; exact number_far u5 u4 hi) fun w pw w1 w2 w3 => by
      obtain ⟨x, g2, px, x1, x2, x3⟩ := printU64R_ends w pw
      refine .done g2 ⟨px, ?_, fun q hq => ?_, (u3.trans w3).trans (x3.mono (by decide))⟩
      · rw [x1, show w.r 2 = u.r 2 from w1, u1]; exact BitVec.sub_add_cancel _ _
      · have ⟨q1, q2⟩ := under_48 hq
        rw [x2, w2 q (by rw [show u.r osR.sp = _ from u1]; exact q2), u2 q q1]
  rw [List.append_nil, List.append_nil] at h
  exact .after g h

/-- `rv print-i64`. -/
def printI64R : Code := [
  (0x0, "130101fe", fun s => s.keep 4 2 (s.r 2 - 32)),  -- addi sp, sp, -32
  (0x4, "1306f101", fun s => s.keep 4 12 (s.r 2 + 31)),  -- addi a2, sp, 31
  (0x8, "9306a000", fun s => s.keep 4 13 10),  -- li a3, 10
  (0xc, "2300d600", fun s => s.store1 4 (s.r 12) ((s.r 13).setWidth 8)),  -- sb a3, 0(a2)
  (0x10, "93080000", fun s => s.keep 4 17 0),  -- li a7, 0
  (0x14, "63560500", fun s => s.on 4 0x20 (!(s.r 10).slt 0)),  -- bgez a0, 12
  (0x18, "3305a040", fun s => s.keep 4 10 (0 - (s.r 10))),  -- neg a0, a0
  (0x1c, "93081000", fun s => s.keep 4 17 1),  -- li a7, 1
  (0x20, "b377d502", fun s => s.keep 4 15 (s.r 10 % (s.r 13))),  -- remu a5, a0, a3
  (0x24, "3355d502", fun s => s.keep 4 10 (divu (s.r 10) (s.r 13))),  -- divu a0, a0, a3
  (0x28, "93870703", fun s => s.keep 4 15 (s.r 15 + 48)),  -- addi a5, a5, 48
  (0x2c, "1306f6ff", fun s => s.keep 4 12 (s.r 12 - 1)),  -- addi a2, a2, -1
  (0x30, "2300f600", fun s => s.store1 4 (s.r 12) ((s.r 15).setWidth 8)),  -- sb a5, 0(a2)
  (0x34, "e31605fe", fun s => s.on 4 0x20 ((s.r 10) != 0)),  -- bnez a0, -20
  (0x38, "63880800", fun s => s.on 4 0x48 ((s.r 17) == 0)),  -- beqz a7, 16
  (0x3c, "9307d002", fun s => s.keep 4 15 45),  -- li a5, 45
  (0x40, "1306f6ff", fun s => s.keep 4 12 (s.r 12 - 1)),  -- addi a2, a2, -1
  (0x44, "2300f600", fun s => s.store1 4 (s.r 12) ((s.r 15).setWidth 8)),  -- sb a5, 0(a2)
  (0x48, "13070102", fun s => s.keep 4 14 (s.r 2 + 32)),  -- addi a4, sp, 32
  (0x4c, "3307c740", fun s => s.keep 4 14 (s.r 14 - (s.r 12))),  -- sub a4, a4, a2
  (0x50, "93050600", fun s => s.keep 4 11 (s.r 12)),  -- mv a1, a2
  (0x54, "13060700", fun s => s.keep 4 12 (s.r 14)),  -- mv a2, a4
  (0x58, "93080004", fun s => s.keep 4 17 64),  -- li a7, 64
  (0x5c, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0x60, "73000000", fun s => s.halt),  -- ecall
  (0x64, "634aa004", fun s => s.on 4 0xb8 ((0 : W).slt (s.r 10))),  -- bgtz a0, 84
  (0x68, "1305b500", fun s => s.keep 4 10 (s.r 10 + 11)),  -- addi a0, a0, 11
  (0x6c, "631e0504", fun s => s.on 4 0xc8 ((s.r 10) != 0)),  -- bnez a0, 92
  (0x70, "93820500", fun s => s.keep 4 5 (s.r 11)),  -- mv t0, a1
  (0x74, "13030600", fun s => s.keep 4 6 (s.r 12)),  -- mv t1, a2
  (0x78, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0x7c, "13152502", fun s => s.keep 4 10 (s.r 10 <<< 34)),  -- slli a0, a0, 34
  (0x80, "13051500", fun s => s.keep 4 10 (s.r 10 + 1)),  -- addi a0, a0, 1
  (0x84, "130101ff", fun s => s.keep 4 2 (s.r 2 - 16)),  -- addi sp, sp, -16
  (0x88, "2330a100", fun s => s.store8 4 (s.r 2) (s.r 10)),  -- sd a0, 0(sp)
  (0x8c, "13050100", fun s => s.keep 4 10 (s.r 2)),  -- mv a0, sp
  (0x90, "93051000", fun s => s.keep 4 11 1),  -- li a1, 1
  (0x94, "13060000", fun s => s.keep 4 12 0),  -- li a2, 0
  (0x98, "93060000", fun s => s.keep 4 13 0),  -- li a3, 0
  (0x9c, "13070000", fun s => s.keep 4 14 0),  -- li a4, 0
  (0xa0, "93089004", fun s => s.keep 4 17 73),  -- li a7, 73
  (0xa4, "73000000", fun s => s.halt),  -- ecall
  (0xa8, "13010101", fun s => s.keep 4 2 (s.r 2 + 16)),  -- addi sp, sp, 16
  (0xac, "93850200", fun s => s.keep 4 11 (s.r 5)),  -- mv a1, t0
  (0xb0, "13060300", fun s => s.keep 4 12 (s.r 6)),  -- mv a2, t1
  (0xb4, "6ff05ffa", fun s => { s with pc := 0x58 }),  -- j -92
  (0xb8, "b385a500", fun s => s.keep 4 11 (s.r 11 + (s.r 10))),  -- add a1, a1, a0
  (0xbc, "6376c500", fun s => s.on 4 0xc8 (!(s.r 10).ult (s.r 12))),  -- bgeu a0, a2, 12
  (0xc0, "3306a640", fun s => s.keep 4 12 (s.r 12 - (s.r 10))),  -- sub a2, a2, a0
  (0xc4, "6ff05ff9", fun s => { s with pc := 0x58 }),  -- j -108
  (0xc8, "13010102", fun s => s.keep 4 2 (s.r 2 + 32))]  -- addi sp, sp, 32
theorem printI64R_bytes : printI64R.fits 0 204 = true ∧ ((Ki.Code.ops.find? (·.name = "rv print-i64")).map (·.code)) = some printI64R.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-i64` on RISC-V: the kernel is asked to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printI64R_asks (s : State) (hp : s.pc = 0) : Reach printI64R s 0x60 fun w => Asks w 17 10 11 12 64 (line (s.r 10).toInt) ∧ w.r 2 = s.r 2 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 2 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [2, 5, 6, 10, 11, 12, 13, 14, 15, 17] s w ∧
    w.r 11 = s.r 2 - BitVec.ofNat 64 (line (s.r 10).toInt).length ∧ (line (s.r 10).toInt).length ≤ 22 := by
  rw [line_signed]
  refine number_written (head := 0x20) (out := 0x38) (a := 10) (p := 12) (t := 13) (g := 17) (L := [10, 12, 15]) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · -- before the loop
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only
    cases h : (r 10).slt 0
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 6 refine Go.next rfl (by walks [h]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, by show r 2 - 32 + 31 = r 2 - 1; bv_omega, rfl, rfl, rfl, by show st1 m (r 2 - 32 + 31) 10 = _; rw [show r 2 - 32 + 31 = r 2 - 1 by bv_omega], by rest⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 8 refine Go.next rfl (by walks [h]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, by show r 2 - 32 + 31 = r 2 - 1; bv_omega, rfl, rfl, rfl, by show st1 m (r 2 - 32 + 31) 10 = _; rw [show r 2 - 32 + 31 = r 2 - 1 by bv_omega], by rest⟩
  · -- one digit
    intro s hp ht
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at ht ⊢
    by_cases h : r 10 / 10 = 0
    · rw [ite_eq_left h]
      have e : r 10 - 0 * 10 = r 10 % 10 := by rw [← h]; exact sub_ten _
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 6 refine Go.next rfl (by walks [ht, State.div, lt_ten, quot_ten, rem_ten, divu_ten, lowByte_byte, digit_low, digit_wide, sub_ten, h, e]; rfl) ?_
        exact .refl _
      exact ⟨rfl, h.symm, rfl, rfl, by rest⟩
    · rw [ite_eq_right h]
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 6 refine Go.next rfl (by walks [ht, State.div, lt_ten, quot_ten, rem_ten, divu_ten, lowByte_byte, digit_low, digit_wide, sub_ten, h]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, by rest⟩
  · -- the minus, and what the kernel is given
    intro s hp hg
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at hg ⊢
    generalize (s.r 10).slt 0 = neg at hg ⊢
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
theorem printI64R_ends (s : State) (hp : s.pc = 0xc8) : Reach printI64R s 204 fun w => w.r 2 = s.r 2 + 32 ∧ w.mem = s.mem ∧ Keeps [2] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem printI64R_turns : Turns printI64R osR 0x60 0xa4 0xc8 where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
    · have h3 := not_eleven h2
      have h4 := h2
      rw [eleven] at h2
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [h1, h2, h3, h4]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
  room := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h ⊢
    have h1 := no_room h
    have h3 : r 10 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 16 refine Go.next rfl (by walks [h1, h3, one34]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- `print-i64` on RISC-V: whatever part the kernel takes each time and however often it has no room, the bytes that it takes are the line for the number, all of it and each once. The stack pointer is where it was, and no memory
is written but the 48 bytes under it. -/
theorem printI64R_writes (s : State) (hp : s.pc = 0) {ks : List Nat} (f : Fits ks (line (s.r 10).toInt).length) :
    Says printI64R osR (fun w => w.pc = 204 ∧ w.r 2 = s.r 2 ∧ (∀ q : W, 48 ≤ (q - (s.r 2 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [2, 5, 6, 10, 11, 12, 13, 14, 15, 17] s w) s ks (line (s.r 10).toInt) := by
  obtain ⟨u, g, pu, A, u1, u2, u3, u4, u5⟩ := printI64R_asks s hp
  have h := writes_any (ks2 := []) (out := []) (P := fun w => w.pc = 204 ∧ w.r 2 = s.r 2 ∧ (∀ q : W, 48 ≤ (q - (s.r 2 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [2, 5, 6, 10, 11, 12, 13, 14, 15, 17] s w)
    osR_fine printI64R_turns f (by omega) pu A (fun i hi => by rw [show u.r osR.sp = _ from u1]; exact number_far u5 u4 hi) fun w pw w1 w2 w3 => by
      obtain ⟨x, g2, px, x1, x2, x3⟩ := printI64R_ends w pw
      refine .done g2 ⟨px, ?_, fun q hq => ?_, (u3.trans w3).trans (x3.mono (by decide))⟩
      · rw [x1, show w.r 2 = u.r 2 from w1, u1]; exact BitVec.sub_add_cancel _ _
      · have ⟨q1, q2⟩ := under_48 hq
        rw [x2, w2 q (by rw [show u.r osR.sp = _ from u1]; exact q2), u2 q q1]
  rw [List.append_nil, List.append_nil] at h
  exact .after g h

/-- `rv print-str`. -/
def printStrR : Code := [
  (0x0, "03360500", fun s => s.load 4 12 (s.r 10)),  -- ld a2, 0(a0)
  (0x4, "93058500", fun s => s.keep 4 11 (s.r 10 + 8)),  -- addi a1, a0, 8
  (0x8, "93080004", fun s => s.keep 4 17 64),  -- li a7, 64
  (0xc, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0x10, "73000000", fun s => s.halt),  -- ecall
  (0x14, "634aa004", fun s => s.on 4 0x68 ((0 : W).slt (s.r 10))),  -- bgtz a0, 84
  (0x18, "1305b500", fun s => s.keep 4 10 (s.r 10 + 11)),  -- addi a0, a0, 11
  (0x1c, "631e0504", fun s => s.on 4 0x78 ((s.r 10) != 0)),  -- bnez a0, 92
  (0x20, "93820500", fun s => s.keep 4 5 (s.r 11)),  -- mv t0, a1
  (0x24, "13030600", fun s => s.keep 4 6 (s.r 12)),  -- mv t1, a2
  (0x28, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0x2c, "13152502", fun s => s.keep 4 10 (s.r 10 <<< 34)),  -- slli a0, a0, 34
  (0x30, "13051500", fun s => s.keep 4 10 (s.r 10 + 1)),  -- addi a0, a0, 1
  (0x34, "130101ff", fun s => s.keep 4 2 (s.r 2 - 16)),  -- addi sp, sp, -16
  (0x38, "2330a100", fun s => s.store8 4 (s.r 2) (s.r 10)),  -- sd a0, 0(sp)
  (0x3c, "13050100", fun s => s.keep 4 10 (s.r 2)),  -- mv a0, sp
  (0x40, "93051000", fun s => s.keep 4 11 1),  -- li a1, 1
  (0x44, "13060000", fun s => s.keep 4 12 0),  -- li a2, 0
  (0x48, "93060000", fun s => s.keep 4 13 0),  -- li a3, 0
  (0x4c, "13070000", fun s => s.keep 4 14 0),  -- li a4, 0
  (0x50, "93089004", fun s => s.keep 4 17 73),  -- li a7, 73
  (0x54, "73000000", fun s => s.halt),  -- ecall
  (0x58, "13010101", fun s => s.keep 4 2 (s.r 2 + 16)),  -- addi sp, sp, 16
  (0x5c, "93850200", fun s => s.keep 4 11 (s.r 5)),  -- mv a1, t0
  (0x60, "13060300", fun s => s.keep 4 12 (s.r 6)),  -- mv a2, t1
  (0x64, "6ff05ffa", fun s => { s with pc := 0x8 }),  -- j -92
  (0x68, "b385a500", fun s => s.keep 4 11 (s.r 11 + (s.r 10))),  -- add a1, a1, a0
  (0x6c, "6376c500", fun s => s.on 4 0x78 (!(s.r 10).ult (s.r 12))),  -- bgeu a0, a2, 12
  (0x70, "3306a640", fun s => s.keep 4 12 (s.r 12 - (s.r 10))),  -- sub a2, a2, a0
  (0x74, "6ff05ff9", fun s => { s with pc := 0x8 }),  -- j -108
  (0x78, "130101ff", fun s => s.keep 4 2 (s.r 2 - 16)),  -- addi sp, sp, -16
  (0x7c, "9306a000", fun s => s.keep 4 13 10),  -- li a3, 10
  (0x80, "2300d100", fun s => s.store1 4 (s.r 2) ((s.r 13).setWidth 8)),  -- sb a3, 0(sp)
  (0x84, "93050100", fun s => s.keep 4 11 (s.r 2)),  -- mv a1, sp
  (0x88, "13061000", fun s => s.keep 4 12 1),  -- li a2, 1
  (0x8c, "93080004", fun s => s.keep 4 17 64),  -- li a7, 64
  (0x90, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0x94, "73000000", fun s => s.halt),  -- ecall
  (0x98, "634aa004", fun s => s.on 4 0xec ((0 : W).slt (s.r 10))),  -- bgtz a0, 84
  (0x9c, "1305b500", fun s => s.keep 4 10 (s.r 10 + 11)),  -- addi a0, a0, 11
  (0xa0, "631e0504", fun s => s.on 4 0xfc ((s.r 10) != 0)),  -- bnez a0, 92
  (0xa4, "93820500", fun s => s.keep 4 5 (s.r 11)),  -- mv t0, a1
  (0xa8, "13030600", fun s => s.keep 4 6 (s.r 12)),  -- mv t1, a2
  (0xac, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0xb0, "13152502", fun s => s.keep 4 10 (s.r 10 <<< 34)),  -- slli a0, a0, 34
  (0xb4, "13051500", fun s => s.keep 4 10 (s.r 10 + 1)),  -- addi a0, a0, 1
  (0xb8, "130101ff", fun s => s.keep 4 2 (s.r 2 - 16)),  -- addi sp, sp, -16
  (0xbc, "2330a100", fun s => s.store8 4 (s.r 2) (s.r 10)),  -- sd a0, 0(sp)
  (0xc0, "13050100", fun s => s.keep 4 10 (s.r 2)),  -- mv a0, sp
  (0xc4, "93051000", fun s => s.keep 4 11 1),  -- li a1, 1
  (0xc8, "13060000", fun s => s.keep 4 12 0),  -- li a2, 0
  (0xcc, "93060000", fun s => s.keep 4 13 0),  -- li a3, 0
  (0xd0, "13070000", fun s => s.keep 4 14 0),  -- li a4, 0
  (0xd4, "93089004", fun s => s.keep 4 17 73),  -- li a7, 73
  (0xd8, "73000000", fun s => s.halt),  -- ecall
  (0xdc, "13010101", fun s => s.keep 4 2 (s.r 2 + 16)),  -- addi sp, sp, 16
  (0xe0, "93850200", fun s => s.keep 4 11 (s.r 5)),  -- mv a1, t0
  (0xe4, "13060300", fun s => s.keep 4 12 (s.r 6)),  -- mv a2, t1
  (0xe8, "6ff05ffa", fun s => { s with pc := 0x8c }),  -- j -92
  (0xec, "b385a500", fun s => s.keep 4 11 (s.r 11 + (s.r 10))),  -- add a1, a1, a0
  (0xf0, "6376c500", fun s => s.on 4 0xfc (!(s.r 10).ult (s.r 12))),  -- bgeu a0, a2, 12
  (0xf4, "3306a640", fun s => s.keep 4 12 (s.r 12 - (s.r 10))),  -- sub a2, a2, a0
  (0xf8, "6ff05ff9", fun s => { s with pc := 0x8c }),  -- j -108
  (0xfc, "13010101", fun s => s.keep 4 2 (s.r 2 + 16))]  -- addi sp, sp, 16
theorem printStrR_bytes : printStrR.fits 0 256 = true ∧ ((Ki.Code.ops.find? (·.name = "rv print-str")).map (·.code)) = some printStrR.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-str` on RISC-V: the kernel is asked to write the bytes of the string, -/
theorem printStrR_asks (s : State) (hp : s.pc = 0) (text : List (BitVec 8)) (h : Holds s.mem (s.r 10 + 8) text) (hl : (wd s.mem (s.r 10)).toNat = text.length) :
    Reach printStrR s 0x10 fun w => Asks w 17 10 11 12 64 text ∧ w.mem = s.mem ∧ Keeps [5, 6, 10, 11, 12, 13, 14, 15, 17] s w ∧ w.r 11 = s.r 10 + 8 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 4 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, hl, h⟩, rfl, by rest, rfl⟩
/-- and then the end of the line. -/
theorem printStrR_line (s : State) (hp : s.pc = 0x78) : Reach printStrR s 0x94 fun w => Asks w 17 10 11 12 64 [10] ∧ w.r 2 = s.r 2 - 16 ∧
    (∀ q : W, q ≠ s.r 2 - 16 → w.mem q = s.mem q) ∧ Keeps [2, 5, 6, 10, 11, 12, 13, 14, 15, 17] s w ∧ w.r 11 = s.r 2 - 16 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 7 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, rfl, one_byte _ _ _⟩, rfl, fun q hq => by simp only [st1]; rw [ite_eq_right hq], by rest, rfl⟩
theorem printStrR_ends (s : State) (hp : s.pc = 0xfc) : Reach printStrR s 256 fun w => w.r 2 = s.r 2 + 16 ∧ w.mem = s.mem ∧ Keeps [2] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem printStrR_turns : Turns printStrR osR 0x10 0x54 0x78 where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
    · have h3 := not_eleven h2
      have h4 := h2
      rw [eleven] at h2
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [h1, h2, h3, h4]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
  room := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h ⊢
    have h1 := no_room h
    have h3 : r 10 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 16 refine Go.next rfl (by walks [h1, h3, one34]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
theorem printStrR_turns1 : Turns printStrR osR 0x94 0xd8 0xfc where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
    · have h3 := not_eleven h2
      have h4 := h2
      rw [eleven] at h2
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [h1, h2, h3, h4]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
  room := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR] at h ⊢
    have h1 := no_room h
    have h3 : r 10 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 16 refine Go.next rfl (by walks [h1, h3, one34]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osR]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- `print-str` on RISC-V: the bytes that the kernel takes are the string and the end of the line, whatever part it takes each time and however often it has no room. -/
theorem printStrR_writes (s : State) (hp : s.pc = 0) (text : List (BitVec 8)) (h : Holds s.mem (s.r 10 + 8) text) (hl : (wd s.mem (s.r 10)).toNat = text.length) (hb : text.length < 2 ^ 62)
    (far : ∀ i < text.length, 16 ≤ (s.r 10 + 8 + BitVec.ofNat 64 i - (s.r 2 - 16)).toNat) {ks ks2 : List Nat} (f : Fits ks text.length) (f2 : Fits ks2 1) :
    Says printStrR osR (fun w => w.pc = 256 ∧ w.r 2 = s.r 2 ∧ (∀ q : W, 32 ≤ (q - (s.r 2 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [2, 5, 6, 10, 11, 12, 13, 14, 15, 17] s w) s (ks ++ ks2) (text ++ [10]) := by
  obtain ⟨u, g, pu, A, u1, u2, u3⟩ := printStrR_asks s hp text h hl
  have sp1 : u.r 2 = s.r 2 := u2 2 (by decide)
  refine .after g (writes_any osR_fine printStrR_turns f hb pu A (fun i hi => by rw [show u.r osR.sp = _ from sp1, show u.r osR.adr = _ from u3]; exact far i hi) fun w pw w1 w2 w3 => ?_)
  obtain ⟨x, g2, px, B, x1, x2, x3, x4⟩ := printStrR_line w pw
  have w1 : w.r 2 = s.r 2 := w1.trans sp1
  rw [w1] at x1 x2 x4
  rw [show u.r osR.sp = _ from sp1] at w2
  have e := writes_any (ks2 := []) (out := []) (P := fun w => w.pc = 256 ∧ w.r 2 = s.r 2 ∧ (∀ q : W, 32 ≤ (q - (s.r 2 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [2, 5, 6, 10, 11, 12, 13, 14, 15, 17] s w)
    osR_fine printStrR_turns1 (text := [10]) f2 (by decide) px B (fun i hi => by rw [show x.r osR.sp = _ from x1, show x.r osR.adr = _ from x4]; exact line_far _ i hi) fun y py y1 y2 y3 => by
      obtain ⟨z, g3, pz, z1, z2, z3⟩ := printStrR_ends y py
      refine .done g3 ⟨pz, ?_, fun q hq => ?_, ((((u2.mono (by decide)).trans w3).trans x3).trans y3).trans (z3.mono (by decide))⟩
      · rw [z1, show y.r 2 = x.r 2 from y1, x1]; exact BitVec.sub_add_cancel _ _
      · have ⟨q1, q2, q3⟩ := under_32 hq
        rw [z2, y2 q (by rw [show x.r osR.sp = _ from x1]; exact q3), x2 q q2, w2 q q1, u1]
  rw [List.append_nil, List.append_nil] at e
  exact .after g2 e

end Ki.Vec
