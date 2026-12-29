import Ki.Code.Writes
import Ki.Code.X86
/-! `print-u64`, `print-i64` and `print-str` on one of the machines: what the kernel is asked to write, and that it is asked again until all is written.
Written by experiment/dotproof/heap.py. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-- How the kernel is called: x86-64. -/
def osX : Os := { nr := 0, fd := 7, adr := 6, len := 2, ans := 0, sp := 4, no := 1, poll := 7, k1 := 8, k2 := 9, down := 8, lost := [0, 1, 11], all := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11], calls := [17, 65, 78, 113, 126, 161], long := 2 }
theorem osX_fine : osX.fine := ⟨by decide, by decide, by decide⟩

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
  (0x43, "4885c0", fun s => s.cmp 3 (s.r 0) 0),  -- test rax,rax
  (0x46, "7f37", fun s => s.jump 2 0x7f fun a b => b.slt a),  -- jg 0x7f
  (0x48, "4883f8f5", fun s => s.cmp 4 (s.r 0) 0xfffffffffffffff5),  -- cmp rax,0xfffffffffffffff5
  (0x4c, "7539", fun s => s.jump 2 0x87 fun a b => a != b),  -- jne 0x87
  (0x4e, "4989f0", fun s => s.keep 3 8 (s.r 6)),  -- mov r8,rsi
  (0x51, "4989d1", fun s => s.keep 3 9 (s.r 2)),  -- mov r9,rdx
  (0x54, "48b80100000004000000", fun s => s.keep 10 0 0x400000001),  -- movabs rax,0x400000001
  (0x5e, "50", fun s => (s.store8 0 (s.r 4 - 8) (s.r 0)).keep 1 4 (s.r 4 - 8)),  -- push rax
  (0x5f, "4889e7", fun s => s.keep 3 7 (s.r 4)),  -- mov rdi,rsp
  (0x62, "be01000000", fun s => s.keep 5 6 1),  -- mov esi,0x1
  (0x67, "baffffffff", fun s => s.keep 5 2 0xffffffff),  -- mov edx,0xffffffff
  (0x6c, "b807000000", fun s => s.keep 5 0 7),  -- mov eax,0x7
  (0x71, "0f05", fun s => s.halt),  -- syscall
  (0x73, "4883c408", fun s => s.set 4 4 (s.r 4 + 8)),  -- add rsp,0x8
  (0x77, "4c89c6", fun s => s.keep 3 6 (s.r 8)),  -- mov rsi,r8
  (0x7a, "4c89ca", fun s => s.keep 3 2 (s.r 9)),  -- mov rdx,r9
  (0x7d, "ebb8", fun s => { s with pc := 0x37 }),  -- jmp 0x37
  (0x7f, "4801c6", fun s => s.set 3 6 (s.r 6 + s.r 0)),  -- add rsi,rax
  (0x82, "4829c2", fun s => (s.keep 3 2 (s.r 2 - s.r 0)).cmp 0 (s.r 2) (s.r 0)),  -- sub rdx,rax
  (0x85, "77b0", fun s => s.jump 2 0x37 fun a b => b.ult a),  -- ja 0x37
  (0x87, "4883c420", fun s => s.set 4 4 (s.r 4 + 32))]  -- add rsp,0x20
theorem printU64X_bytes : printU64X.fits 0 139 = true ∧ ((Ki.Code.ops.find? (·.name = "print-u64")).map (·.code)) = some printU64X.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-u64` on x86-64: the kernel is asked to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printU64X_asks (s : State) (hp : s.pc = 0) : Reach printU64X s 0x41 fun w => Asks w 0 7 6 2 1 (line ((s.r 0).toNat : Int)) ∧ w.r 4 = s.r 4 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 4 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7, 8, 9, 11] s w ∧
    w.r 6 = s.r 4 - BitVec.ofNat 64 (line ((s.r 0).toNat : Int)).length ∧ (line ((s.r 0).toNat : Int)).length ≤ 22 := by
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
/-- At the end the stack pointer is put back. -/
theorem printU64X_ends (s : State) (hp : s.pc = 0x87) : Reach printU64X s 139 fun w => w.r 4 = s.r 4 + 32 ∧ w.mem = s.mem ∧ Keeps [4] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem printU64X_turns : Turns printU64X osX 0x41 0x71 0x87 where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX] at h ⊢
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
    simp only [osX] at h ⊢
    have h1 := no_room h
    have h3 : r 0 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 12 refine Go.next rfl (by walks [h1, h2, h3]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- `print-u64` on x86-64: whatever part the kernel takes each time and however often it has no room, the bytes that it takes are the line for the number, all of it and each once. The stack pointer is where it was, and no memory
is written but the 48 bytes under it. -/
theorem printU64X_writes (s : State) (hp : s.pc = 0) {ks : List Nat} (f : Fits ks (line ((s.r 0).toNat : Int)).length) :
    Says printU64X osX (fun w => w.pc = 139 ∧ w.r 4 = s.r 4 ∧ (∀ q : W, 48 ≤ (q - (s.r 4 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7, 8, 9, 11] s w) s ks (line ((s.r 0).toNat : Int)) := by
  obtain ⟨u, g, pu, A, u1, u2, u3, u4, u5⟩ := printU64X_asks s hp
  have h := writes_any (ks2 := []) (out := []) (P := fun w => w.pc = 139 ∧ w.r 4 = s.r 4 ∧ (∀ q : W, 48 ≤ (q - (s.r 4 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7, 8, 9, 11] s w)
    osX_fine printU64X_turns f (by omega) pu A (fun i hi => by rw [show u.r osX.sp = _ from u1]; exact number_far u5 u4 hi) fun w pw w1 w2 w3 => by
      obtain ⟨x, g2, px, x1, x2, x3⟩ := printU64X_ends w pw
      refine .done g2 ⟨px, ?_, fun q hq => ?_, (u3.trans w3).trans (x3.mono (by decide))⟩
      · rw [x1, show w.r 4 = u.r 4 from w1, u1]; exact BitVec.sub_add_cancel _ _
      · have ⟨q1, q2⟩ := under_48 hq
        rw [x2, w2 q (by rw [show u.r osX.sp = _ from u1]; exact q2), u2 q q1]
  rw [List.append_nil, List.append_nil] at h
  exact .after g h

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
  (0x50, "4885c0", fun s => s.cmp 3 (s.r 0) 0),  -- test rax,rax
  (0x53, "7f37", fun s => s.jump 2 0x8c fun a b => b.slt a),  -- jg 0x8c
  (0x55, "4883f8f5", fun s => s.cmp 4 (s.r 0) 0xfffffffffffffff5),  -- cmp rax,0xfffffffffffffff5
  (0x59, "7539", fun s => s.jump 2 0x94 fun a b => a != b),  -- jne 0x94
  (0x5b, "4989f0", fun s => s.keep 3 8 (s.r 6)),  -- mov r8,rsi
  (0x5e, "4989d1", fun s => s.keep 3 9 (s.r 2)),  -- mov r9,rdx
  (0x61, "48b80100000004000000", fun s => s.keep 10 0 0x400000001),  -- movabs rax,0x400000001
  (0x6b, "50", fun s => (s.store8 0 (s.r 4 - 8) (s.r 0)).keep 1 4 (s.r 4 - 8)),  -- push rax
  (0x6c, "4889e7", fun s => s.keep 3 7 (s.r 4)),  -- mov rdi,rsp
  (0x6f, "be01000000", fun s => s.keep 5 6 1),  -- mov esi,0x1
  (0x74, "baffffffff", fun s => s.keep 5 2 0xffffffff),  -- mov edx,0xffffffff
  (0x79, "b807000000", fun s => s.keep 5 0 7),  -- mov eax,0x7
  (0x7e, "0f05", fun s => s.halt),  -- syscall
  (0x80, "4883c408", fun s => s.set 4 4 (s.r 4 + 8)),  -- add rsp,0x8
  (0x84, "4c89c6", fun s => s.keep 3 6 (s.r 8)),  -- mov rsi,r8
  (0x87, "4c89ca", fun s => s.keep 3 2 (s.r 9)),  -- mov rdx,r9
  (0x8a, "ebb8", fun s => { s with pc := 0x44 }),  -- jmp 0x44
  (0x8c, "4801c6", fun s => s.set 3 6 (s.r 6 + s.r 0)),  -- add rsi,rax
  (0x8f, "4829c2", fun s => (s.keep 3 2 (s.r 2 - s.r 0)).cmp 0 (s.r 2) (s.r 0)),  -- sub rdx,rax
  (0x92, "77b0", fun s => s.jump 2 0x44 fun a b => b.ult a),  -- ja 0x44
  (0x94, "4883c420", fun s => s.set 4 4 (s.r 4 + 32))]  -- add rsp,0x20
theorem printI64X_bytes : printI64X.fits 0 152 = true ∧ ((Ki.Code.ops.find? (·.name = "print-i64")).map (·.code)) = some printI64X.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-i64` on x86-64: the kernel is asked to write, and what it is to write is the line for the number. Only the 32 bytes under the stack pointer are used. -/
theorem printI64X_asks (s : State) (hp : s.pc = 0) : Reach printI64X s 0x4e fun w => Asks w 0 7 6 2 1 (line (s.r 0).toInt) ∧ w.r 4 = s.r 4 - 32 ∧
    (∀ q : W, 32 ≤ (q - (s.r 4 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7, 8, 9, 11] s w ∧
    w.r 6 = s.r 4 - BitVec.ofNat 64 (line (s.r 0).toInt).length ∧ (line (s.r 0).toInt).length ≤ 22 := by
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
/-- At the end the stack pointer is put back. -/
theorem printI64X_ends (s : State) (hp : s.pc = 0x94) : Reach printI64X s 152 fun w => w.r 4 = s.r 4 + 32 ∧ w.mem = s.mem ∧ Keeps [4] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem printI64X_turns : Turns printI64X osX 0x4e 0x7e 0x94 where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX] at h ⊢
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
    simp only [osX] at h ⊢
    have h1 := no_room h
    have h3 : r 0 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 12 refine Go.next rfl (by walks [h1, h2, h3]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- `print-i64` on x86-64: whatever part the kernel takes each time and however often it has no room, the bytes that it takes are the line for the number, all of it and each once. The stack pointer is where it was, and no memory
is written but the 48 bytes under it. -/
theorem printI64X_writes (s : State) (hp : s.pc = 0) {ks : List Nat} (f : Fits ks (line (s.r 0).toInt).length) :
    Says printI64X osX (fun w => w.pc = 152 ∧ w.r 4 = s.r 4 ∧ (∀ q : W, 48 ≤ (q - (s.r 4 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7, 8, 9, 11] s w) s ks (line (s.r 0).toInt) := by
  obtain ⟨u, g, pu, A, u1, u2, u3, u4, u5⟩ := printI64X_asks s hp
  have h := writes_any (ks2 := []) (out := []) (P := fun w => w.pc = 152 ∧ w.r 4 = s.r 4 ∧ (∀ q : W, 48 ≤ (q - (s.r 4 - 48)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7, 8, 9, 11] s w)
    osX_fine printI64X_turns f (by omega) pu A (fun i hi => by rw [show u.r osX.sp = _ from u1]; exact number_far u5 u4 hi) fun w pw w1 w2 w3 => by
      obtain ⟨x, g2, px, x1, x2, x3⟩ := printI64X_ends w pw
      refine .done g2 ⟨px, ?_, fun q hq => ?_, (u3.trans w3).trans (x3.mono (by decide))⟩
      · rw [x1, show w.r 4 = u.r 4 from w1, u1]; exact BitVec.sub_add_cancel _ _
      · have ⟨q1, q2⟩ := under_48 hq
        rw [x2, w2 q (by rw [show u.r osX.sp = _ from u1]; exact q2), u2 q q1]
  rw [List.append_nil, List.append_nil] at h
  exact .after g h

/-- `print-str`. -/
def printStrX : Code := [
  (0x0, "488b10", fun s => s.load 3 2 (s.r 0)),  -- mov rdx,QWORD PTR [rax]
  (0x3, "488d7008", fun s => s.keep 4 6 (s.r 0 + 8)),  -- lea rsi,[rax+0x8]
  (0x7, "bf01000000", fun s => s.keep 5 7 1),  -- mov edi,0x1
  (0xc, "b801000000", fun s => s.keep 5 0 1),  -- mov eax,0x1
  (0x11, "0f05", fun s => s.halt),  -- syscall
  (0x13, "4885c0", fun s => s.cmp 3 (s.r 0) 0),  -- test rax,rax
  (0x16, "7f37", fun s => s.jump 2 0x4f fun a b => b.slt a),  -- jg 0x4f
  (0x18, "4883f8f5", fun s => s.cmp 4 (s.r 0) 0xfffffffffffffff5),  -- cmp rax,0xfffffffffffffff5
  (0x1c, "7539", fun s => s.jump 2 0x57 fun a b => a != b),  -- jne 0x57
  (0x1e, "4989f0", fun s => s.keep 3 8 (s.r 6)),  -- mov r8,rsi
  (0x21, "4989d1", fun s => s.keep 3 9 (s.r 2)),  -- mov r9,rdx
  (0x24, "48b80100000004000000", fun s => s.keep 10 0 0x400000001),  -- movabs rax,0x400000001
  (0x2e, "50", fun s => (s.store8 0 (s.r 4 - 8) (s.r 0)).keep 1 4 (s.r 4 - 8)),  -- push rax
  (0x2f, "4889e7", fun s => s.keep 3 7 (s.r 4)),  -- mov rdi,rsp
  (0x32, "be01000000", fun s => s.keep 5 6 1),  -- mov esi,0x1
  (0x37, "baffffffff", fun s => s.keep 5 2 0xffffffff),  -- mov edx,0xffffffff
  (0x3c, "b807000000", fun s => s.keep 5 0 7),  -- mov eax,0x7
  (0x41, "0f05", fun s => s.halt),  -- syscall
  (0x43, "4883c408", fun s => s.set 4 4 (s.r 4 + 8)),  -- add rsp,0x8
  (0x47, "4c89c6", fun s => s.keep 3 6 (s.r 8)),  -- mov rsi,r8
  (0x4a, "4c89ca", fun s => s.keep 3 2 (s.r 9)),  -- mov rdx,r9
  (0x4d, "ebb8", fun s => { s with pc := 0x7 }),  -- jmp 0x7
  (0x4f, "4801c6", fun s => s.set 3 6 (s.r 6 + s.r 0)),  -- add rsi,rax
  (0x52, "4829c2", fun s => (s.keep 3 2 (s.r 2 - s.r 0)).cmp 0 (s.r 2) (s.r 0)),  -- sub rdx,rax
  (0x55, "77b0", fun s => s.jump 2 0x7 fun a b => b.ult a),  -- ja 0x7
  (0x57, "4883ec10", fun s => (s.keep 4 4 (s.r 4 - 16)).cmp 0 (s.r 4) 16),  -- sub rsp,0x10
  (0x5b, "c604240a", fun s => s.store1 4 (s.r 4) 10),  -- mov BYTE PTR [rsp],0xa
  (0x5f, "4889e6", fun s => s.keep 3 6 (s.r 4)),  -- mov rsi,rsp
  (0x62, "ba01000000", fun s => s.keep 5 2 1),  -- mov edx,0x1
  (0x67, "bf01000000", fun s => s.keep 5 7 1),  -- mov edi,0x1
  (0x6c, "b801000000", fun s => s.keep 5 0 1),  -- mov eax,0x1
  (0x71, "0f05", fun s => s.halt),  -- syscall
  (0x73, "4885c0", fun s => s.cmp 3 (s.r 0) 0),  -- test rax,rax
  (0x76, "7f37", fun s => s.jump 2 0xaf fun a b => b.slt a),  -- jg 0xaf
  (0x78, "4883f8f5", fun s => s.cmp 4 (s.r 0) 0xfffffffffffffff5),  -- cmp rax,0xfffffffffffffff5
  (0x7c, "7539", fun s => s.jump 2 0xb7 fun a b => a != b),  -- jne 0xb7
  (0x7e, "4989f0", fun s => s.keep 3 8 (s.r 6)),  -- mov r8,rsi
  (0x81, "4989d1", fun s => s.keep 3 9 (s.r 2)),  -- mov r9,rdx
  (0x84, "48b80100000004000000", fun s => s.keep 10 0 0x400000001),  -- movabs rax,0x400000001
  (0x8e, "50", fun s => (s.store8 0 (s.r 4 - 8) (s.r 0)).keep 1 4 (s.r 4 - 8)),  -- push rax
  (0x8f, "4889e7", fun s => s.keep 3 7 (s.r 4)),  -- mov rdi,rsp
  (0x92, "be01000000", fun s => s.keep 5 6 1),  -- mov esi,0x1
  (0x97, "baffffffff", fun s => s.keep 5 2 0xffffffff),  -- mov edx,0xffffffff
  (0x9c, "b807000000", fun s => s.keep 5 0 7),  -- mov eax,0x7
  (0xa1, "0f05", fun s => s.halt),  -- syscall
  (0xa3, "4883c408", fun s => s.set 4 4 (s.r 4 + 8)),  -- add rsp,0x8
  (0xa7, "4c89c6", fun s => s.keep 3 6 (s.r 8)),  -- mov rsi,r8
  (0xaa, "4c89ca", fun s => s.keep 3 2 (s.r 9)),  -- mov rdx,r9
  (0xad, "ebb8", fun s => { s with pc := 0x67 }),  -- jmp 0x67
  (0xaf, "4801c6", fun s => s.set 3 6 (s.r 6 + s.r 0)),  -- add rsi,rax
  (0xb2, "4829c2", fun s => (s.keep 3 2 (s.r 2 - s.r 0)).cmp 0 (s.r 2) (s.r 0)),  -- sub rdx,rax
  (0xb5, "77b0", fun s => s.jump 2 0x67 fun a b => b.ult a),  -- ja 0x67
  (0xb7, "4883c410", fun s => s.set 4 4 (s.r 4 + 16))]  -- add rsp,0x10
theorem printStrX_bytes : printStrX.fits 0 187 = true ∧ ((Ki.Code.ops.find? (·.name = "print-str")).map (·.code)) = some printStrX.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `print-str` on x86-64: the kernel is asked to write the bytes of the string, -/
theorem printStrX_asks (s : State) (hp : s.pc = 0) (text : List (BitVec 8)) (h : Holds s.mem (s.r 0 + 8) text) (hl : (wd s.mem (s.r 0)).toNat = text.length) :
    Reach printStrX s 0x11 fun w => Asks w 0 7 6 2 1 text ∧ w.mem = s.mem ∧ Keeps [0, 1, 2, 3, 6, 7, 8, 9, 11] s w ∧ w.r 6 = s.r 0 + 8 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 4 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, hl, h⟩, rfl, by rest, rfl⟩
/-- and then the end of the line. -/
theorem printStrX_line (s : State) (hp : s.pc = 0x57) : Reach printStrX s 0x71 fun w => Asks w 0 7 6 2 1 [10] ∧ w.r 4 = s.r 4 - 16 ∧
    (∀ q : W, q ≠ s.r 4 - 16 → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7, 8, 9, 11] s w ∧ w.r 6 = s.r 4 - 16 := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 6 refine Go.next rfl (by walks [low_byte]; rfl) ?_
    exact .refl _
  exact ⟨rfl, ⟨rfl, rfl, rfl, one_byte _ _ _⟩, rfl, fun q hq => by simp only [st1]; rw [ite_eq_right hq], by rest, rfl⟩
theorem printStrX_ends (s : State) (hp : s.pc = 0xb7) : Reach printStrX s 187 fun w => w.r 4 = s.r 4 + 16 ∧ w.mem = s.mem ∧ Keeps [4] s w := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · iterate 1 refine Go.next rfl (by walks []; rfl) ?_
    exact .refl _
  exact ⟨rfl, rfl, rfl, by rest⟩
theorem printStrX_turns : Turns printStrX osX 0x11 0x41 0x57 where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX] at h ⊢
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
    simp only [osX] at h ⊢
    have h1 := no_room h
    have h3 : r 0 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 12 refine Go.next rfl (by walks [h1, h2, h3]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
theorem printStrX_turns1 : Turns printStrX osX 0x71 0xa1 0xb7 where
  here := by decide
  more := by
    intro s hp h1 h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
  over := by
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX] at h ⊢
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
    simp only [osX] at h ⊢
    have h1 := no_room h
    have h3 : r 0 + 11 = 0 := by rw [h]; decide
    have h2 := h
    rw [eleven] at h2
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 12 refine Go.next rfl (by walks [h1, h2, h3]; rfl) ?_
      exact .refl _
    exact ⟨rfl, ⟨rfl, rfl, rfl, wd_same _ _ _⟩, rfl, rfl, rfl, rfl, by rest⟩
  again := by
    intro s hp
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only [osX]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
/-- `print-str` on x86-64: the bytes that the kernel takes are the string and the end of the line, whatever part it takes each time and however often it has no room. -/
theorem printStrX_writes (s : State) (hp : s.pc = 0) (text : List (BitVec 8)) (h : Holds s.mem (s.r 0 + 8) text) (hl : (wd s.mem (s.r 0)).toNat = text.length) (hb : text.length < 2 ^ 62)
    (far : ∀ i < text.length, 16 ≤ (s.r 0 + 8 + BitVec.ofNat 64 i - (s.r 4 - 16)).toNat) {ks ks2 : List Nat} (f : Fits ks text.length) (f2 : Fits ks2 1) :
    Says printStrX osX (fun w => w.pc = 187 ∧ w.r 4 = s.r 4 ∧ (∀ q : W, 32 ≤ (q - (s.r 4 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7, 8, 9, 11] s w) s (ks ++ ks2) (text ++ [10]) := by
  obtain ⟨u, g, pu, A, u1, u2, u3⟩ := printStrX_asks s hp text h hl
  have sp1 : u.r 4 = s.r 4 := u2 4 (by decide)
  refine .after g (writes_any osX_fine printStrX_turns f hb pu A (fun i hi => by rw [show u.r osX.sp = _ from sp1, show u.r osX.adr = _ from u3]; exact far i hi) fun w pw w1 w2 w3 => ?_)
  obtain ⟨x, g2, px, B, x1, x2, x3, x4⟩ := printStrX_line w pw
  have w1 : w.r 4 = s.r 4 := w1.trans sp1
  rw [w1] at x1 x2 x4
  rw [show u.r osX.sp = _ from sp1] at w2
  have e := writes_any (ks2 := []) (out := []) (P := fun w => w.pc = 187 ∧ w.r 4 = s.r 4 ∧ (∀ q : W, 32 ≤ (q - (s.r 4 - 32)).toNat → w.mem q = s.mem q) ∧ Keeps [0, 1, 2, 3, 4, 6, 7, 8, 9, 11] s w)
    osX_fine printStrX_turns1 (text := [10]) f2 (by decide) px B (fun i hi => by rw [show x.r osX.sp = _ from x1, show x.r osX.adr = _ from x4]; exact line_far _ i hi) fun y py y1 y2 y3 => by
      obtain ⟨z, g3, pz, z1, z2, z3⟩ := printStrX_ends y py
      refine .done g3 ⟨pz, ?_, fun q hq => ?_, ((((u2.mono (by decide)).trans w3).trans x3).trans y3).trans (z3.mono (by decide))⟩
      · rw [z1, show y.r 4 = x.r 4 from y1, x1]; exact BitVec.sub_add_cancel _ _
      · have ⟨q1, q2, q3⟩ := under_32 hq
        rw [z2, y2 q (by rw [show x.r osX.sp = _ from x1]; exact q3), x2 q q2, w2 q q1, u1]
  rw [List.append_nil, List.append_nil] at e
  exact .after g2 e

end Ki.Vec
