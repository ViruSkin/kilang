import Ki.Code.Digits
import Ki.Code.X86
/-! `print-u64`, `print-i64` and `print-str` on the three machines: what the kernel is asked to write. The call itself is where the walk stops; nothing is said of what the kernel does.
Written by experiment/dotproof/heap.py. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-- `print-u64`. -/
def printU64X : Code := [
  (0x0, "4883ec20", fun s => (s.keep 4 4 (s.r 4 - 32)).cmp 0 (s.r 4) 32),  -- sub rsp,0x20
  (0x4, "488d74241f", fun s => s.keep 5 6 (s.r 4 + 31)),  -- lea rsi,[rsp+0x1f]
  (0x9, "c6060a", fun s => s.store1 3 (s.r 6) 10),  -- mov BYTE PTR [rsi],0xa
  (0xc, "b90a000000", fun s => s.keep 5 1 10),  -- mov ecx,0xa
  (0x11, "31db", fun s => s.set 2 3 0),  -- xor ebx,ebx
  (0x13, "31d2", fun s => s.set 2 2 0),  -- xor edx,edx
  (0x15, "48f7f1", fun s => s.div 3 1),  -- div rcx
  (0x18, "80c230", fun s => s.set 3 2 (lowByte (s.r 2) ((s.r 2).setWidth 8 + 48))),  -- add dl,0x30
  (0x1b, "48ffce", fun s => s.set 3 6 (s.r 6 - 1)),  -- dec rsi
  (0x1e, "8816", fun s => s.store1 2 (s.r 6) ((s.r 2).setWidth 8)),  -- mov BYTE PTR [rsi],dl
  (0x20, "4885c0", fun s => s.cmp 3 (s.r 0) 0),  -- test rax,rax
  (0x23, "75ee", fun s => s.jump 2 0x13 fun a b => a != b),  -- jne 0x13
  (0x25, "85db", fun s => s.cmp 2 (wide (low (s.r 3))) 0),  -- test ebx,ebx
  (0x27, "7406", fun s => s.jump 2 0x2f fun a b => a == b),  -- je 0x2f
  (0x29, "48ffce", fun s => s.set 3 6 (s.r 6 - 1)),  -- dec rsi
  (0x2c, "c6062d", fun s => s.store1 3 (s.r 6) 45),  -- mov BYTE PTR [rsi],0x2d
  (0x2f, "488d542420", fun s => s.keep 5 2 (s.r 4 + 32)),  -- lea rdx,[rsp+0x20]
  (0x34, "4829f2", fun s => (s.keep 3 2 (s.r 2 - s.r 6)).cmp 0 (s.r 2) (s.r 6)),  -- sub rdx,rsi
  (0x37, "bf01000000", fun s => s.keep 5 7 1),  -- mov edi,0x1
  (0x3c, "b801000000", fun s => s.keep 5 0 1),  -- mov eax,0x1
  (0x41, "0f05", fun s => s.halt),  -- syscall
  (0x43, "4883c420", fun s => s.set 4 4 (s.r 4 + 32))]  -- add rsp,0x20
theorem printU64X_bytes : printU64X.fits 0 71 = true ∧ ((Ki.Code.ops.find? (·.name = "print-u64")).map (·.code)) = some printU64X.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-u64` on x86-64: the kernel is asked once to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printU64X_asks (s : State) (hp : s.pc = 0) : Reach printU64X s 0x41 fun w => Asks w 0 7 6 2 1 (line ((s.r 0).toNat : Int)) ∧ w.r 4 = s.r 4 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 4 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7] s w := by
  rw [line_unsigned]
  refine number_written (head := 0x13) (out := 0x25) (a := 0) (p := 6) (t := 1) (g := 3) (L := [0, 2, 6]) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · -- before the loop
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 5 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, by show r 4 - 32 + 31 = r 4 - 1; bv_omega, rfl, rfl, rfl, by show st1 m (r 4 - 32 + 31) 10 = _; rw [show r 4 - 32 + 31 = r 4 - 1 by bv_omega], by rest⟩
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
      · iterate 6 refine Go.next rfl (by walks [hg, low_zero, low_one, one_zero]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
    · simp only [Bool.false_eq_true, ite_false, ite_true] at hg ⊢
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 8 refine Go.next rfl (by walks [hg, low_zero, low_one, one_zero]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- After the call the stack pointer is put back. -/
theorem printU64X_ends (s : State) (hp : s.pc = 0x43) : Reach printU64X s 71 fun w => w.r 4 = s.r 4 + 32 ∧ w.mem = s.mem ∧ Keeps [4] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

/-- `print-i64`. -/
def printI64X : Code := [
  (0x0, "4883ec20", fun s => (s.keep 4 4 (s.r 4 - 32)).cmp 0 (s.r 4) 32),  -- sub rsp,0x20
  (0x4, "488d74241f", fun s => s.keep 5 6 (s.r 4 + 31)),  -- lea rsi,[rsp+0x1f]
  (0x9, "c6060a", fun s => s.store1 3 (s.r 6) 10),  -- mov BYTE PTR [rsi],0xa
  (0xc, "b90a000000", fun s => s.keep 5 1 10),  -- mov ecx,0xa
  (0x11, "31db", fun s => s.set 2 3 0),  -- xor ebx,ebx
  (0x13, "4885c0", fun s => s.cmp 3 (s.r 0) 0),  -- test rax,rax
  (0x16, "7908", fun s => s.jump 2 0x20 fun a b => !a.slt b),  -- jns 0x20
  (0x18, "48f7d8", fun s => s.set 3 0 (0 - s.r 0)),  -- neg rax
  (0x1b, "bb01000000", fun s => s.keep 5 3 1),  -- mov ebx,0x1
  (0x20, "31d2", fun s => s.set 2 2 0),  -- xor edx,edx
  (0x22, "48f7f1", fun s => s.div 3 1),  -- div rcx
  (0x25, "80c230", fun s => s.set 3 2 (lowByte (s.r 2) ((s.r 2).setWidth 8 + 48))),  -- add dl,0x30
  (0x28, "48ffce", fun s => s.set 3 6 (s.r 6 - 1)),  -- dec rsi
  (0x2b, "8816", fun s => s.store1 2 (s.r 6) ((s.r 2).setWidth 8)),  -- mov BYTE PTR [rsi],dl
  (0x2d, "4885c0", fun s => s.cmp 3 (s.r 0) 0),  -- test rax,rax
  (0x30, "75ee", fun s => s.jump 2 0x20 fun a b => a != b),  -- jne 0x20
  (0x32, "85db", fun s => s.cmp 2 (wide (low (s.r 3))) 0),  -- test ebx,ebx
  (0x34, "7406", fun s => s.jump 2 0x3c fun a b => a == b),  -- je 0x3c
  (0x36, "48ffce", fun s => s.set 3 6 (s.r 6 - 1)),  -- dec rsi
  (0x39, "c6062d", fun s => s.store1 3 (s.r 6) 45),  -- mov BYTE PTR [rsi],0x2d
  (0x3c, "488d542420", fun s => s.keep 5 2 (s.r 4 + 32)),  -- lea rdx,[rsp+0x20]
  (0x41, "4829f2", fun s => (s.keep 3 2 (s.r 2 - s.r 6)).cmp 0 (s.r 2) (s.r 6)),  -- sub rdx,rsi
  (0x44, "bf01000000", fun s => s.keep 5 7 1),  -- mov edi,0x1
  (0x49, "b801000000", fun s => s.keep 5 0 1),  -- mov eax,0x1
  (0x4e, "0f05", fun s => s.halt),  -- syscall
  (0x50, "4883c420", fun s => s.set 4 4 (s.r 4 + 32))]  -- add rsp,0x20
theorem printI64X_bytes : printI64X.fits 0 84 = true ∧ ((Ki.Code.ops.find? (·.name = "print-i64")).map (·.code)) = some printI64X.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-i64` on x86-64: the kernel is asked once to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printI64X_asks (s : State) (hp : s.pc = 0) : Reach printI64X s 0x4e fun w => Asks w 0 7 6 2 1 (line (s.r 0).toInt) ∧ w.r 4 = s.r 4 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 4 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7] s w := by
  rw [line_signed]
  refine number_written (head := 0x20) (out := 0x32) (a := 0) (p := 6) (t := 1) (g := 3) (L := [0, 2, 6]) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · -- before the loop
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only
    cases h : (r 0).slt 0
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [h]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, by show r 4 - 32 + 31 = r 4 - 1; bv_omega, rfl, rfl, rfl, by show st1 m (r 4 - 32 + 31) 10 = _; rw [show r 4 - 32 + 31 = r 4 - 1 by bv_omega], by rest⟩
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 9 refine Go.next rfl (by walks [h]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, by show r 4 - 32 + 31 = r 4 - 1; bv_omega, rfl, rfl, rfl, by show st1 m (r 4 - 32 + 31) 10 = _; rw [show r 4 - 32 + 31 = r 4 - 1 by bv_omega], by rest⟩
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
      · iterate 6 refine Go.next rfl (by walks [hg, low_zero, low_one, one_zero]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
    · simp only [Bool.false_eq_true, ite_false, ite_true] at hg ⊢
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 8 refine Go.next rfl (by walks [hg, low_zero, low_one, one_zero]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- After the call the stack pointer is put back. -/
theorem printI64X_ends (s : State) (hp : s.pc = 0x50) : Reach printI64X s 84 fun w => w.r 4 = s.r 4 + 32 ∧ w.mem = s.mem ∧ Keeps [4] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

/-- `print-str`. -/
def printStrX : Code := [
  (0x0, "488b10", fun s => s.load 3 2 (s.r 0)),  -- mov rdx,QWORD PTR [rax]
  (0x3, "488d7008", fun s => s.keep 4 6 (s.r 0 + 8)),  -- lea rsi,[rax+0x8]
  (0x7, "bf01000000", fun s => s.keep 5 7 1),  -- mov edi,0x1
  (0xc, "b801000000", fun s => s.keep 5 0 1),  -- mov eax,0x1
  (0x11, "0f05", fun s => s.halt),  -- syscall
  (0x13, "4883ec10", fun s => (s.keep 4 4 (s.r 4 - 16)).cmp 0 (s.r 4) 16),  -- sub rsp,0x10
  (0x17, "c604240a", fun s => s.store1 4 (s.r 4) 10),  -- mov BYTE PTR [rsp],0xa
  (0x1b, "4889e6", fun s => s.keep 3 6 (s.r 4)),  -- mov rsi,rsp
  (0x1e, "ba01000000", fun s => s.keep 5 2 1),  -- mov edx,0x1
  (0x23, "bf01000000", fun s => s.keep 5 7 1),  -- mov edi,0x1
  (0x28, "b801000000", fun s => s.keep 5 0 1),  -- mov eax,0x1
  (0x2d, "0f05", fun s => s.halt),  -- syscall
  (0x2f, "4883c410", fun s => s.set 4 4 (s.r 4 + 16))]  -- add rsp,0x10
theorem printStrX_bytes : printStrX.fits 0 51 = true ∧ ((Ki.Code.ops.find? (·.name = "print-str")).map (·.code)) = some printStrX.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-str` on x86-64: the kernel is asked to write the bytes of the string, -/
theorem printStrX_asks (s : State) (hp : s.pc = 0) (text : List (BitVec 8)) (h : Holds s.mem (s.r 0 + 8) text) (hl : (wd s.mem (s.r 0)).toNat = text.length) :
    Reach printStrX s 0x11 fun w => Asks w 0 7 6 2 1 text ∧ w.mem = s.mem ∧ Keeps [0, 1, 2, 3, 6, 7] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 4 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, hl, h⟩, rfl, by rest⟩
/-- and then, whatever it gave back, the end of the line. -/
theorem printStrX_line (s : State) (hp : s.pc = 0x13) : Reach printStrX s 0x2d fun w => Asks w 0 7 6 2 1 [10] ∧ w.r 4 = s.r 4 - 16 ∧
    (∀ q : W, q ≠ s.r 4 - 16 → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 6 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, rfl, one_byte _ _ _⟩, rfl, fun q hq => by simp only [st1]; rw [ite_eq_right hq], by rest⟩
theorem printStrX_ends (s : State) (hp : s.pc = 0x2f) : Reach printStrX s 51 fun w => w.r 4 = s.r 4 + 16 ∧ w.mem = s.mem ∧ Keeps [4] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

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
  (0x50, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0x54, "080880d2", fun s => s.keep 4 8 64),  -- mov x8, #64
  (0x58, "010000d4", fun s => s.halt),  -- svc #0
  (0x5c, "ff830091", fun s => s.keep 4 31 (s.r 31 + 32))]  -- add sp, sp, #32
theorem printU64A_bytes : printU64A.fits 0 96 = true ∧ ((Ki.Code.ops.find? (·.name = "arm print-u64")).map (·.code)) = some printU64A.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-u64` on AArch64: the kernel is asked once to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printU64A_asks (s : State) (hp : s.pc = 0) : Reach printU64A s 0x58 fun w => Asks w 8 0 1 2 64 (line ((s.r 0).toNat : Int)) ∧ w.r 31 = s.r 31 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 31 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 7, 8, 31] s w := by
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
/-- After the call the stack pointer is put back. -/
theorem printU64A_ends (s : State) (hp : s.pc = 0x5c) : Reach printU64A s 96 fun w => w.r 31 = s.r 31 + 32 ∧ w.mem = s.mem ∧ Keeps [31] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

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
  (0x60, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0x64, "080880d2", fun s => s.keep 4 8 64),  -- mov x8, #64
  (0x68, "010000d4", fun s => s.halt),  -- svc #0
  (0x6c, "ff830091", fun s => s.keep 4 31 (s.r 31 + 32))]  -- add sp, sp, #32
theorem printI64A_bytes : printI64A.fits 0 112 = true ∧ ((Ki.Code.ops.find? (·.name = "arm print-i64")).map (·.code)) = some printI64A.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-i64` on AArch64: the kernel is asked once to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printI64A_asks (s : State) (hp : s.pc = 0) : Reach printI64A s 0x68 fun w => Asks w 8 0 1 2 64 (line (s.r 0).toInt) ∧ w.r 31 = s.r 31 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 31 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 7, 8, 31] s w := by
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
/-- After the call the stack pointer is put back. -/
theorem printI64A_ends (s : State) (hp : s.pc = 0x6c) : Reach printI64A s 112 fun w => w.r 31 = s.r 31 + 32 ∧ w.mem = s.mem ∧ Keeps [31] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

/-- `arm print-str`. -/
def printStrA : Code := [
  (0x0, "020040f9", fun s => s.load 4 2 (s.r 0)),  -- ldr x2, [x0]
  (0x4, "01200091", fun s => s.keep 4 1 (s.r 0 + 8)),  -- add x1, x0, #8
  (0x8, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0xc, "080880d2", fun s => s.keep 4 8 64),  -- mov x8, #64
  (0x10, "010000d4", fun s => s.halt),  -- svc #0
  (0x14, "ff4300d1", fun s => s.keep 4 31 (s.r 31 - 16)),  -- sub sp, sp, #16
  (0x18, "430180d2", fun s => s.keep 4 3 10),  -- mov x3, #10
  (0x1c, "e3030039", fun s => s.store1 4 (s.r 31) ((s.r 3).setWidth 8)),  -- strb w3, [sp]
  (0x20, "200080d2", fun s => s.keep 4 0 1),  -- mov x0, #1
  (0x24, "e1030091", fun s => s.keep 4 1 (s.r 31)),  -- mov x1, sp
  (0x28, "220080d2", fun s => s.keep 4 2 1),  -- mov x2, #1
  (0x2c, "080880d2", fun s => s.keep 4 8 64),  -- mov x8, #64
  (0x30, "010000d4", fun s => s.halt),  -- svc #0
  (0x34, "ff430091", fun s => s.keep 4 31 (s.r 31 + 16))]  -- add sp, sp, #16
theorem printStrA_bytes : printStrA.fits 0 56 = true ∧ ((Ki.Code.ops.find? (·.name = "arm print-str")).map (·.code)) = some printStrA.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-str` on AArch64: the kernel is asked to write the bytes of the string, -/
theorem printStrA_asks (s : State) (hp : s.pc = 0) (text : List (BitVec 8)) (h : Holds s.mem (s.r 0 + 8) text) (hl : (wd s.mem (s.r 0)).toNat = text.length) :
    Reach printStrA s 0x10 fun w => Asks w 8 0 1 2 64 text ∧ w.mem = s.mem ∧ Keeps [0, 1, 2, 3, 4, 5, 7, 8] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 4 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, hl, h⟩, rfl, by rest⟩
/-- and then, whatever it gave back, the end of the line. -/
theorem printStrA_line (s : State) (hp : s.pc = 0x14) : Reach printStrA s 0x30 fun w => Asks w 8 0 1 2 64 [10] ∧ w.r 31 = s.r 31 - 16 ∧
    (∀ q : W, q ≠ s.r 31 - 16 → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 5, 7, 8, 31] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 7 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, rfl, one_byte _ _ _⟩, rfl, fun q hq => by simp only [st1]; rw [ite_eq_right hq], by rest⟩
theorem printStrA_ends (s : State) (hp : s.pc = 0x34) : Reach printStrA s 56 fun w => w.r 31 = s.r 31 + 16 ∧ w.mem = s.mem ∧ Keeps [31] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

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
  (0x4c, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0x50, "93080004", fun s => s.keep 4 17 64),  -- li a7, 64
  (0x54, "73000000", fun s => s.halt),  -- ecall
  (0x58, "13010102", fun s => s.keep 4 2 (s.r 2 + 32))]  -- addi sp, sp, 32
theorem printU64R_bytes : printU64R.fits 0 92 = true ∧ ((Ki.Code.ops.find? (·.name = "rv print-u64")).map (·.code)) = some printU64R.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-u64` on RISC-V: the kernel is asked once to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printU64R_asks (s : State) (hp : s.pc = 0) : Reach printU64R s 0x54 fun w => Asks w 17 10 11 12 64 (line ((s.r 10).toNat : Int)) ∧ w.r 2 = s.r 2 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 2 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [2, 10, 11, 12, 13, 14, 15, 17] s w := by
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
/-- After the call the stack pointer is put back. -/
theorem printU64R_ends (s : State) (hp : s.pc = 0x58) : Reach printU64R s 92 fun w => w.r 2 = s.r 2 + 32 ∧ w.mem = s.mem ∧ Keeps [2] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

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
  (0x58, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0x5c, "93080004", fun s => s.keep 4 17 64),  -- li a7, 64
  (0x60, "73000000", fun s => s.halt),  -- ecall
  (0x64, "13010102", fun s => s.keep 4 2 (s.r 2 + 32))]  -- addi sp, sp, 32
theorem printI64R_bytes : printI64R.fits 0 104 = true ∧ ((Ki.Code.ops.find? (·.name = "rv print-i64")).map (·.code)) = some printI64R.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-i64` on RISC-V: the kernel is asked once to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printI64R_asks (s : State) (hp : s.pc = 0) : Reach printI64R s 0x60 fun w => Asks w 17 10 11 12 64 (line (s.r 10).toInt) ∧ w.r 2 = s.r 2 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 2 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [2, 10, 11, 12, 13, 14, 15, 17] s w := by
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
/-- After the call the stack pointer is put back. -/
theorem printI64R_ends (s : State) (hp : s.pc = 0x64) : Reach printI64R s 104 fun w => w.r 2 = s.r 2 + 32 ∧ w.mem = s.mem ∧ Keeps [2] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

/-- `rv print-str`. -/
def printStrR : Code := [
  (0x0, "03360500", fun s => s.load 4 12 (s.r 10)),  -- ld a2, 0(a0)
  (0x4, "93058500", fun s => s.keep 4 11 (s.r 10 + 8)),  -- addi a1, a0, 8
  (0x8, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0xc, "93080004", fun s => s.keep 4 17 64),  -- li a7, 64
  (0x10, "73000000", fun s => s.halt),  -- ecall
  (0x14, "130101ff", fun s => s.keep 4 2 (s.r 2 - 16)),  -- addi sp, sp, -16
  (0x18, "9306a000", fun s => s.keep 4 13 10),  -- li a3, 10
  (0x1c, "2300d100", fun s => s.store1 4 (s.r 2) ((s.r 13).setWidth 8)),  -- sb a3, 0(sp)
  (0x20, "13051000", fun s => s.keep 4 10 1),  -- li a0, 1
  (0x24, "93050100", fun s => s.keep 4 11 (s.r 2)),  -- mv a1, sp
  (0x28, "13061000", fun s => s.keep 4 12 1),  -- li a2, 1
  (0x2c, "93080004", fun s => s.keep 4 17 64),  -- li a7, 64
  (0x30, "73000000", fun s => s.halt),  -- ecall
  (0x34, "13010101", fun s => s.keep 4 2 (s.r 2 + 16))]  -- addi sp, sp, 16
theorem printStrR_bytes : printStrR.fits 0 56 = true ∧ ((Ki.Code.ops.find? (·.name = "rv print-str")).map (·.code)) = some printStrR.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-str` on RISC-V: the kernel is asked to write the bytes of the string, -/
theorem printStrR_asks (s : State) (hp : s.pc = 0) (text : List (BitVec 8)) (h : Holds s.mem (s.r 10 + 8) text) (hl : (wd s.mem (s.r 10)).toNat = text.length) :
    Reach printStrR s 0x10 fun w => Asks w 17 10 11 12 64 text ∧ w.mem = s.mem ∧ Keeps [10, 11, 12, 13, 14, 15, 17] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 4 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, hl, h⟩, rfl, by rest⟩
/-- and then, whatever it gave back, the end of the line. -/
theorem printStrR_line (s : State) (hp : s.pc = 0x14) : Reach printStrR s 0x30 fun w => Asks w 17 10 11 12 64 [10] ∧ w.r 2 = s.r 2 - 16 ∧
    (∀ q : W, q ≠ s.r 2 - 16 → w.mem q = s.mem q) ∧ Keeps [2, 10, 11, 12, 13, 14, 15, 17] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 7 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, rfl, one_byte _ _ _⟩, rfl, fun q hq => by simp only [st1]; rw [ite_eq_right hq], by rest⟩
theorem printStrR_ends (s : State) (hp : s.pc = 0x34) : Reach printStrR s 56 fun w => w.r 2 = s.r 2 + 16 ∧ w.mem = s.mem ∧ Keeps [2] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩

end Ki.Vec
