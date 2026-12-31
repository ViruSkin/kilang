import Ki.Code.Each
/-! The loops of `move` and `fill`: the instructions (written by experiment/dotproof/move.py), then that they come to the memory of `Vec.moved` and `Vec.filled`. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def mvx (E : Env) : Code := [
  (0x0, "4889f0", fun s => s.keep 3 0 (s.r 6)),  -- mov rax,rsi
  (0x3, "4829f8", fun s => s.set 3 0 (s.r 0 - s.r 7)),  -- sub rax,rdi
  (0x6, "48c1e803", fun s => s.set 4 0 (s.r 0 >>> 3)),  -- shr rax,0x3
  (0xa, "4c39c0", fun s => s.cmp 3 (s.r 0) (s.r 8)),  -- cmp rax,r8
  (0xd, "7219", fun s => s.jump 2 40 fun a b => a.ult b),  -- jb 0x28
  (0xf, "4d85c0", fun s => s.cmp 3 (s.r 8) 0),  -- test r8,r8
  (0x12, "7423", fun s => s.jump 2 55 fun a b => a == b),  -- je 0x37
  (0x14, "31c0", fun s => s.set 2 0 0),  -- xor eax,eax
  (0x16, "488b0cc7", fun s => s.keep 4 1 (ld s.mem (s.r 7 + s.r 0 * 8) 8)),  -- mov rcx,QWORD PTR [rdi+rax*8]
  (0x1a, "48890cc6", fun s => s.store8 4 (s.r 6 + s.r 0 * 8) (s.r 1)),  -- mov QWORD PTR [rsi+rax*8],rcx
  (0x1e, "48ffc0", fun s => s.set 3 0 (s.r 0 + 1)),  -- inc rax
  (0x21, "4c39c0", fun s => s.cmp 3 (s.r 0) (s.r 8)),  -- cmp rax,r8
  (0x24, "72f0", fun s => s.jump 2 22 fun a b => a.ult b),  -- jb 0x16
  (0x26, "eb0f", fun s => { s with pc := 55 }),  -- jmp 0x37
  (0x28, "4a8b4cc7f8", fun s => s.keep 5 1 (ld s.mem (s.r 7 + s.r 8 * 8 + 0xfffffffffffffff8) 8)),  -- mov rcx,QWORD PTR [rdi+r8*8-0x8]
  (0x2d, "4a894cc6f8", fun s => s.store8 5 (s.r 6 + s.r 8 * 8 + 0xfffffffffffffff8) (s.r 1)),  -- mov QWORD PTR [rsi+r8*8-0x8],rcx
  (0x32, "49ffc8", fun s => s.dec 3 8),  -- dec r8
  (0x35, "75f1", fun s => s.jump 2 40 fun a b => a != b)]  -- jne 0x28

theorem mvx_bytes (E : Env) : (mvx E).fits 0 55 = true ∧ ((Ki.Code.ops.find? (·.name = "move")).map (·.code)) = some (mvx E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "move")).map (·.code)) = some (mvx Env.any).bytes)

def mva : Code := [
  (0x0, "400003cb", fun s => s.keep 4 0 (s.r 2 - s.r 3)),  -- sub x0, x2, x3
  (0x4, "00fc43d3", fun s => s.keep 4 0 (s.r 0 >>> 3)),  -- lsr x0, x0, #3
  (0x8, "1f0004eb", fun s => s.cmp 4 (s.r 0) (s.r 4)),  -- cmp x0, x4
  (0xc, "03010054", fun s => s.jump 4 44 fun a b => a.ult b),  -- b.lo #32
  (0x10, "010080d2", fun s => s.keep 4 1 0),  -- mov x1, #0
  (0x14, "3f0004eb", fun s => s.cmp 4 (s.r 1) (s.r 4)),  -- cmp x1, x4
  (0x18, "22010054", fun s => s.jump 4 60 fun a b => !a.ult b),  -- b.hs #36
  (0x1c, "607861f8", fun s => s.keep 4 0 (ld s.mem (s.r 3 + s.r 1 * 8) 8)),  -- ldr x0, [x3, x1, lsl #3]
  (0x20, "407821f8", fun s => s.store8 4 (s.r 2 + s.r 1 * 8) (s.r 0)),  -- str x0, [x2, x1, lsl #3]
  (0x24, "21040091", fun s => s.keep 4 1 (s.r 1 + 1)),  -- add x1, x1, #1
  (0x28, "fbffff17", fun s => { s with pc := 20 }),  -- b #-20
  (0x2c, "840400d1", fun s => s.keep 4 4 (s.r 4 - 1)),  -- sub x4, x4, #1
  (0x30, "607864f8", fun s => s.keep 4 0 (ld s.mem (s.r 3 + s.r 4 * 8) 8)),  -- ldr x0, [x3, x4, lsl #3]
  (0x34, "407824f8", fun s => s.store8 4 (s.r 2 + s.r 4 * 8) (s.r 0)),  -- str x0, [x2, x4, lsl #3]
  (0x38, "a4ffffb5", fun s => (s.cmp 0 (s.r 4) 0).jump 4 44 fun a b => a != b)]  -- cbnz x4, #-12

theorem mva_bytes (E : Env) : (mva).fits 0 60 = true ∧ ((Ki.Code.ops.find? (·.name = "arm move")).map (·.code)) = some (mva).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "arm move")).map (·.code)) = some (mva).bytes)

def mvr : Code := [
  (0x0, "3305d640", fun s => s.keep 4 10 (s.r 12 - s.r 13)),  -- sub a0, a2, a3
  (0x4, "13553500", fun s => s.keep 4 10 (s.r 10 >>> 3)),  -- srli a0, a0, 3
  (0x8, "6360e502", fun s => (s.cmp 0 (s.r 10) (s.r 14)).jump 4 40 fun a b => a.ult b),  -- bltu a0, a4, 32
  (0xc, "63000704", fun s => (s.cmp 0 (s.r 14) 0).jump 4 76 fun a b => a == b),  -- beqz a4, 64
  (0x10, "03b50600", fun s => s.keep 4 10 (ld s.mem (s.r 13) 8)),  -- ld a0, 0(a3)
  (0x14, "2330a600", fun s => s.store8 4 (s.r 12) (s.r 10)),  -- sd a0, 0(a2)
  (0x18, "93868600", fun s => s.keep 4 13 (s.r 13 + 8)),  -- addi a3, a3, 8
  (0x1c, "13068600", fun s => s.keep 4 12 (s.r 12 + 8)),  -- addi a2, a2, 8
  (0x20, "1307f7ff", fun s => s.keep 4 14 (s.r 14 + 0xffffffffffffffff)),  -- addi a4, a4, -1
  (0x24, "6ff09ffe", fun s => { s with pc := 12 }),  -- j -24
  (0x28, "13153700", fun s => s.keep 4 10 (s.r 14 * 8)),  -- slli a0, a4, 3
  (0x2c, "3306a600", fun s => s.keep 4 12 (s.r 12 + s.r 10)),  -- add a2, a2, a0
  (0x30, "b386a600", fun s => s.keep 4 13 (s.r 13 + s.r 10)),  -- add a3, a3, a0
  (0x34, "938686ff", fun s => s.keep 4 13 (s.r 13 + 0xfffffffffffffff8)),  -- addi a3, a3, -8
  (0x38, "130686ff", fun s => s.keep 4 12 (s.r 12 + 0xfffffffffffffff8)),  -- addi a2, a2, -8
  (0x3c, "03b50600", fun s => s.keep 4 10 (ld s.mem (s.r 13) 8)),  -- ld a0, 0(a3)
  (0x40, "2330a600", fun s => s.store8 4 (s.r 12) (s.r 10)),  -- sd a0, 0(a2)
  (0x44, "1307f7ff", fun s => s.keep 4 14 (s.r 14 + 0xffffffffffffffff)),  -- addi a4, a4, -1
  (0x48, "e31607fe", fun s => (s.cmp 0 (s.r 14) 0).jump 4 52 fun a b => a != b)]  -- bnez a4, -20

theorem mvr_bytes (E : Env) : (mvr).fits 0 76 = true ∧ ((Ki.Code.ops.find? (·.name = "rv move")).map (·.code)) = some (mvr).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "rv move")).map (·.code)) = some (mvr).bytes)

def flx (E : Env) : Code := [
  (0x0, "4d85c0", fun s => s.cmp 3 (s.r 8) 0),  -- test r8,r8
  (0x3, "740a", fun s => s.jump 2 15 fun a b => a == b),  -- je 0xf
  (0x5, "4a8944c6f8", fun s => s.store8 5 (s.r 6 + s.r 8 * 8 + 0xfffffffffffffff8) (s.r 0)),  -- mov QWORD PTR [rsi+r8*8-0x8],rax
  (0xa, "49ffc8", fun s => s.dec 3 8),  -- dec r8
  (0xd, "75f6", fun s => s.jump 2 5 fun a b => a != b)]  -- jne 0x5

theorem flx_bytes (E : Env) : (flx E).fits 0 15 = true ∧ ((Ki.Code.ops.find? (·.name = "fill")).map (·.code)) = some (flx E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "fill")).map (·.code)) = some (flx Env.any).bytes)

def fla : Code := [
  (0x0, "840000b4", fun s => (s.cmp 0 (s.r 4) 0).jump 4 16 fun a b => a == b),  -- cbz x4, #16
  (0x4, "840400d1", fun s => s.keep 4 4 (s.r 4 - 1)),  -- sub x4, x4, #1
  (0x8, "407824f8", fun s => s.store8 4 (s.r 2 + s.r 4 * 8) (s.r 0)),  -- str x0, [x2, x4, lsl #3]
  (0xc, "fdffff17", fun s => { s with pc := 0 })]  -- b #-12

theorem fla_bytes (E : Env) : (fla).fits 0 16 = true ∧ ((Ki.Code.ops.find? (·.name = "arm fill")).map (·.code)) = some (fla).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "arm fill")).map (·.code)) = some (fla).bytes)

def flr : Code := [
  (0x0, "630a0700", fun s => (s.cmp 0 (s.r 14) 0).jump 4 20 fun a b => a == b),  -- beqz a4, 20
  (0x4, "2330a600", fun s => s.store8 4 (s.r 12) (s.r 10)),  -- sd a0, 0(a2)
  (0x8, "13068600", fun s => s.keep 4 12 (s.r 12 + 8)),  -- addi a2, a2, 8
  (0xc, "1307f7ff", fun s => s.keep 4 14 (s.r 14 + 0xffffffffffffffff)),  -- addi a4, a4, -1
  (0x10, "6ff01fff", fun s => { s with pc := 0 })]  -- j -16

theorem flr_bytes (E : Env) : (flr).fits 0 20 = true ∧ ((Ki.Code.ops.find? (·.name = "rv fill")).map (·.code)) = some (flr).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "rv fill")).map (·.code)) = some (flr).bytes)

/-! ### The memory after one more element -/

theorem ld_byte (m : W → BitVec 8) (a : W) {t : Nat} (h : t < 8) : (ld m a 8 >>> (8 * t)).setWidth 8 = m (a + BitVec.ofNat 64 t) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  rw [ld_bit _ _ _ _ (by omega), show (8 * t + i) / 8 = t by omega, show (8 * t + i) % 8 = i by omega]
theorem moved_none (m : W → BitVec 8) (y x : W) (k : Nat) : moved m y x k k = m := by
  funext q; exact ite_eq_right fun h => by omega
theorem filled_none (m : W → BitVec 8) (y v : W) (k : Nat) : filled m y v k k = m := by
  funext q; exact ite_eq_right fun h => by omega
theorem off (y q : W) {k : Nat} (h : 8 * (k + 1) ≤ 2 ^ 64) (g : (q - (y + BitVec.ofNat 64 (8 * k))).toNat < 8) : (q - y).toNat = 8 * k + (q - (y + BitVec.ofNat 64 (8 * k))).toNat := by bv_omega
theorem off' (y q : W) {k : Nat} (h : 8 * (k + 1) ≤ 2 ^ 64) (g : ¬ (q - (y + BitVec.ofNat 64 (8 * k))).toNat < 8) : ¬ (8 * k ≤ (q - y).toNat ∧ (q - y).toNat < 8 * (k + 1)) := by bv_omega
theorem src_off (y x : W) (e : Nat) (h : e < 2 ^ 64) : (x + BitVec.ofNat 64 e - y).toNat = (2 ^ 64 - (y - x).toNat + e) % 2 ^ 64 := by
  rw [show x + BitVec.ofNat 64 e - y = BitVec.ofNat 64 e - (y - x) by bv_omega, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem src_at (y x q : W) {k t : Nat} (e : (q - y).toNat = 8 * k + t) : x + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 t = x + (q - y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem src_at' (x : W) (k t : Nat) : x + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 t = x + BitVec.ofNat 64 (8 * k + t) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
/-- From the first on: element k is read where nothing has been written yet. -/
theorem moved_up {m : W → BitVec 8} {y x a b : W} {k : Nat} (h : 8 * (k + 1) ≤ (y - x).toNat) (ha : a = y + BitVec.ofNat 64 (8 * k)) (hb : b = x + BitVec.ofNat 64 (8 * k)) :
    st8 (moved m y x 0 k) a (ld (moved m y x 0 k) b 8) = moved m y x 0 (k + 1) := by
  subst ha hb
  funext q; unfold st8
  by_cases g : (q - (y + BitVec.ofNat 64 (8 * k))).toNat < 8
  · have e := off y q (by omega) g
    rw [ite_eq_left g, ld_byte _ _ g]
    generalize ht : (q - (y + BitVec.ofNat 64 (8 * k))).toNat = t at g e
    unfold moved
    have hd := (y - x).isLt; have hq := (q - y).isLt
    rw [ite_eq_right (fun c => by rw [src_at', src_off y x _ (by omega)] at c; omega), ite_eq_left ⟨by omega, by omega⟩, src_at y x q e]
  · have e := off' y q (by omega) g
    rw [ite_eq_right g]; unfold moved
    by_cases c : (q - y).toNat < 8 * k
    · rw [ite_eq_left ⟨by omega, c⟩, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right fun d => c d.2, ite_eq_right fun d => e ⟨by omega, d.2⟩]
/-- From the last back: the same, if the second part begins less than its length before the first. -/
theorem moved_down {m : W → BitVec 8} {y x a b : W} {k n : Nat} (hk : k < n) (h : (y - x).toNat + 8 * n ≤ 2 ^ 64) (ha : a = y + BitVec.ofNat 64 (8 * k)) (hb : b = x + BitVec.ofNat 64 (8 * k)) :
    st8 (moved m y x (k + 1) n) a (ld (moved m y x (k + 1) n) b 8) = moved m y x k n := by
  subst ha hb
  funext q; unfold st8
  by_cases g : (q - (y + BitVec.ofNat 64 (8 * k))).toNat < 8
  · have e := off y q (by omega) g
    rw [ite_eq_left g, ld_byte _ _ g]
    generalize ht : (q - (y + BitVec.ofNat 64 (8 * k))).toNat = t at g e
    unfold moved
    have hd := (y - x).isLt; have hq := (q - y).isLt
    rw [ite_eq_right (fun c => by rw [src_at', src_off y x _ (by omega)] at c; omega), ite_eq_left ⟨by omega, by omega⟩, src_at y x q e]
  · have e := off' y q (by omega) g
    rw [ite_eq_right g]; unfold moved
    by_cases c : 8 * (k + 1) ≤ (q - y).toNat ∧ (q - y).toNat < 8 * n
    · rw [ite_eq_left c, ite_eq_left ⟨by omega, c.2⟩]
    · rw [ite_eq_right c, ite_eq_right fun d => c ⟨by omega, d.2⟩]
theorem filled_byte (y v q : W) {k : Nat} (h : 8 * (k + 1) ≤ 2 ^ 64) (g : (q - (y + BitVec.ofNat 64 (8 * k))).toNat < 8) : (q - (y + BitVec.ofNat 64 (8 * k))).toNat = (q - y).toNat % 8 := by
  rw [off y q h g]; omega
theorem filled_up {m : W → BitVec 8} {y v a : W} {k : Nat} (h : 8 * (k + 1) ≤ 2 ^ 64) (ha : a = y + BitVec.ofNat 64 (8 * k)) : st8 (filled m y v 0 k) a v = filled m y v 0 (k + 1) := by
  subst ha
  funext q; unfold st8
  by_cases g : (q - (y + BitVec.ofNat 64 (8 * k))).toNat < 8
  · have e := off y q h g
    rw [ite_eq_left g, filled_byte y v q h g]; exact (ite_eq_left ⟨by omega, by omega⟩).symm
  · have e := off' y q h g
    rw [ite_eq_right g]; unfold filled
    by_cases c : (q - y).toNat < 8 * k
    · rw [ite_eq_left ⟨by omega, c⟩, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right fun d => c d.2, ite_eq_right fun d => e ⟨by omega, d.2⟩]
theorem filled_down {m : W → BitVec 8} {y v a : W} {k n : Nat} (hk : k < n) (h : 8 * n ≤ 2 ^ 64) (ha : a = y + BitVec.ofNat 64 (8 * k)) : st8 (filled m y v (k + 1) n) a v = filled m y v k n := by
  subst ha
  funext q; unfold st8
  by_cases g : (q - (y + BitVec.ofNat 64 (8 * k))).toNat < 8
  · have e := off y q (by omega) g
    rw [ite_eq_left g, filled_byte y v q (by omega) g]; exact (ite_eq_left ⟨by omega, by omega⟩).symm
  · have e := off' y q (by omega) g
    rw [ite_eq_right g]; unfold filled
    by_cases c : 8 * (k + 1) ≤ (q - y).toNat ∧ (q - y).toNat < 8 * n
    · rw [ite_eq_left c, ite_eq_left ⟨by omega, c.2⟩]
    · rw [ite_eq_right c, ite_eq_right fun d => c ⟨by omega, d.2⟩]

/-! What the registers say of the numbers. -/
theorem at_up {p r : W} {k : Nat} (h : r.toNat = k) : p + r * 8 = p + BitVec.ofNat 64 (8 * k) := by subst h; bv_omega
theorem at_down {p r : W} {k : Nat} (h : r.toNat = k + 1) : p + r * 8 + 0xfffffffffffffff8 = p + BitVec.ofNat 64 (8 * k) := by bv_omega
theorem up_one {r : W} {k n : Nat} (h : r.toNat = k) (g : k < n) (l : n < 2 ^ 64) : (r + 1).toNat = k + 1 := by bv_omega
theorem down_one {r : W} {k : Nat} (h : r.toNat = k + 1) : (r - 1).toNat = k := by bv_omega
theorem down_two {r : W} {k : Nat} (h : r.toNat = k + 1) : (r + 0xffffffffffffffff).toNat = k := by bv_omega
theorem is_zero {r : W} (h : r.toNat = 0) : (r == 0) = true := by rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq h
theorem not_zero {r : W} {k : Nat} (h : r.toNat = k + 1) : (r == 0) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; cases h
theorem is_less {a b : W} (h : a.toNat < b.toNat) : a.ult b = true := by simpa [BitVec.ult] using h
theorem not_less {a b : W} (h : ¬ a.toNat < b.toNat) : a.ult b = false := by simpa [BitVec.ult] using h
theorem third (a : W) : (a >>> 3).toNat = a.toNat / 8 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- A run through instructions of which none jumps; the last two may compare and jump, as the facts say. -/
macro "goes" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (walk [State.dec, bne, $ls,*]))

/-! ### x86-64 -/

theorem mvx_up (E : Env) {m : W → BitVec 8} : ∀ (j k : Nat) (s : State), s.pc = 0x16 → (s.r 0).toNat = k → (s.r 8).toNat = k + j + 1 → 8 * (s.r 8).toNat ≤ (s.r 6 - s.r 7).toNat → s.mem = moved m (s.r 6) (s.r 7) 0 k →
    Reach (mvx E) s 55 fun u => u.mem = moved m (s.r 6) (s.r 7) 0 (s.r 8).toNat ∧ Keeps [0, 1, 8] s u := by
  intro j
  induction j with
  | zero =>
    intro k ⟨pc, r, v, fl, m'⟩ hp h0 h8 hd hm
    cases hp; simp only at h0 h8 hd hm ⊢; subst hm
    have c : (r 0 + 1).ult (r 8) = false := not_less (by rw [up_one h0 (Nat.lt_succ_self k) (by omega)]; omega)
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · goes [c]
    exact ⟨rfl, (moved_up (by omega) (at_up h0) (at_up h0)).trans (by rw [h8]), by rest⟩
  | succ j ih =>
    intro k ⟨pc, r, v, fl, m'⟩ hp h0 h8 hd hm
    cases hp; simp only at h0 h8 hd hm ⊢; subst hm
    have c : (r 0 + 1).ult (r 8) = true := is_less (by rw [up_one h0 (Nat.lt_succ_self k) (by omega)]; omega)
    have one : Reach (mvx E) ⟨0x16, r, v, fl, moved m (r 6) (r 7) 0 k⟩ 0x16 fun u => u.r 0 = r 0 + 1 ∧ u.r 6 = r 6 ∧ u.r 7 = r 7 ∧ u.r 8 = r 8 ∧ u.mem = moved m (r 6) (r 7) 0 (k + 1) ∧ ∀ q, q ∉ [0, 1, 8] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 5 refine Go.next rfl (by walks [c]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, moved_up (by omega) (at_up h0) (at_up h0), by rest⟩
    refine one.trans fun t pt ⟨t0, t6, t7, t8, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih (k + 1) t pt (by rw [t0]; exact up_one h0 (Nat.lt_succ_self k) (by omega)) (by rw [t8]; omega) (by rw [t6, t7, t8]; exact hd) (by rw [tm, t6, t7])
    exact ⟨w, g, w1, by rw [w2, t6, t7, t8], fun q hq => (w3 q hq).trans (tk q hq)⟩
theorem mvx_down (E : Env) {m : W → BitVec 8} {n : Nat} : ∀ (k : Nat) (s : State), s.pc = 0x28 → (s.r 8).toNat = k + 1 → k < n → (s.r 6 - s.r 7).toNat + 8 * n ≤ 2 ^ 64 → s.mem = moved m (s.r 6) (s.r 7) (k + 1) n →
    Reach (mvx E) s 55 fun u => u.mem = moved m (s.r 6) (s.r 7) 0 n ∧ Keeps [0, 1, 8] s u := by
  intro k
  induction k with
  | zero =>
    intro ⟨pc, r, v, fl, m'⟩ hp h8 hk hd hm
    cases hp; simp only at h8 hd hm ⊢; subst hm
    have c := is_zero (down_one h8)
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · goes [c]
    exact ⟨rfl, moved_down hk hd (at_down h8) (at_down h8), by rest⟩
  | succ k ih =>
    intro ⟨pc, r, v, fl, m'⟩ hp h8 hk hd hm
    cases hp; simp only at h8 hd hm ⊢; subst hm
    have c := not_zero (down_one h8)
    have one : Reach (mvx E) ⟨0x28, r, v, fl, moved m (r 6) (r 7) (k + 1 + 1) n⟩ 0x28 fun u => u.r 8 = r 8 - 1 ∧ u.r 6 = r 6 ∧ u.r 7 = r 7 ∧ u.mem = moved m (r 6) (r 7) (k + 1) n ∧ ∀ q, q ∉ [0, 1, 8] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 4 refine Go.next rfl (by walks [State.dec, bne, c]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, moved_down hk hd (at_down h8) (at_down h8), by rest⟩
    refine one.trans fun t pt ⟨t8, t6, t7, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih t pt (by rw [t8]; exact down_one h8) (by omega) (by rw [t6, t7]; exact hd) (by rw [tm, t6, t7])
    exact ⟨w, g, w1, by rw [w2, t6, t7], fun q hq => (w3 q hq).trans (tk q hq)⟩
theorem move_x86 (E : Env) (s : State) (hp : s.pc = 0) (h : 8 * (s.r 8).toNat ≤ (s.r 6 - s.r 7).toNat ∨ (s.r 6 - s.r 7).toNat + 8 * (s.r 8).toNat ≤ 2 ^ 64) :
    Reach (mvx E) s 55 fun u => u.mem = moved s.mem (s.r 6) (s.r 7) 0 (s.r 8).toNat ∧ Keeps [0, 1, 8] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp; simp only at h ⊢
  have t := third (r 6 - r 7)
  by_cases c : (r 6 - r 7).toNat / 8 < (r 8).toNat
  · have c' : ((r 6 - r 7) >>> 3).ult (r 8) = true := is_less (by rw [t]; exact c)
    obtain ⟨k, hk⟩ : ∃ k, (r 8).toNat = k + 1 := ⟨(r 8).toNat - 1, by omega⟩
    have one : Reach (mvx E) ⟨0, r, v, fl, m⟩ 0x28 fun u => u.r 6 = r 6 ∧ u.r 7 = r 7 ∧ u.r 8 = r 8 ∧ u.mem = m ∧ ∀ q, q ∉ [0, 1, 8] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 5 refine Go.next rfl (by walks [c']; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun t pt ⟨t6, t7, t8, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := mvx_down E (m := m) (n := (r 8).toNat) k t pt (by rw [t8]; exact hk) (by omega) (by rw [t6, t7]; omega) (by rw [tm, hk, moved_none])
    exact ⟨w, g, w1, by rw [w2, t6, t7], fun q hq => (w3 q hq).trans (tk q hq)⟩
  · have c' : ((r 6 - r 7) >>> 3).ult (r 8) = false := not_less (by rw [t]; exact c)
    cases hk : (r 8).toNat with
    | zero =>
      have z := is_zero hk
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · goes [c', z]
      exact ⟨rfl, (moved_none _ _ _ _).symm, by rest⟩
    | succ k =>
      have z := not_zero hk
      have one : Reach (mvx E) ⟨0, r, v, fl, m⟩ 0x16 fun u => u.r 0 = 0 ∧ u.r 6 = r 6 ∧ u.r 7 = r 7 ∧ u.r 8 = r 8 ∧ u.mem = m ∧ ∀ q, q ∉ [0, 1, 8] → u.r q = r q := by
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · iterate 8 refine Go.next rfl (by walks [c', z]; rfl) ?_
          exact .refl _
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
      refine one.trans fun t pt ⟨t0, t6, t7, t8, tm, tk⟩ => ?_
      obtain ⟨w, g, w1, w2, w3⟩ := mvx_up E (m := m) k 0 t pt (by rw [t0]; rfl) (by rw [t8, hk]; omega) (by rw [t6, t7, t8]; omega) (by rw [tm, moved_none])
      exact ⟨w, g, w1, by rw [w2, t6, t7, t8, hk], fun q hq => (w3 q hq).trans (tk q hq)⟩

theorem flx_down (E : Env) {m : W → BitVec 8} {n : Nat} : ∀ (k : Nat) (s : State), s.pc = 5 → (s.r 8).toNat = k + 1 → k < n → 8 * n ≤ 2 ^ 64 → s.mem = filled m (s.r 6) (s.r 0) (k + 1) n →
    Reach (flx E) s 15 fun u => u.mem = filled m (s.r 6) (s.r 0) 0 n ∧ Keeps [8] s u := by
  intro k
  induction k with
  | zero =>
    intro ⟨pc, r, v, fl, m'⟩ hp h8 hk hd hm
    cases hp; simp only at h8 hm ⊢; subst hm
    have c := is_zero (down_one h8)
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · goes [c]
    exact ⟨rfl, filled_down hk hd (at_down h8), by rest⟩
  | succ k ih =>
    intro ⟨pc, r, v, fl, m'⟩ hp h8 hk hd hm
    cases hp; simp only at h8 hm ⊢; subst hm
    have c := not_zero (down_one h8)
    have one : Reach (flx E) ⟨5, r, v, fl, filled m (r 6) (r 0) (k + 1 + 1) n⟩ 5 fun u => u.r 8 = r 8 - 1 ∧ u.r 6 = r 6 ∧ u.r 0 = r 0 ∧ u.mem = filled m (r 6) (r 0) (k + 1) n ∧ ∀ q, q ∉ [8] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [State.dec, bne, c]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, filled_down hk hd (at_down h8), by rest⟩
    refine one.trans fun t pt ⟨t8, t6, t0, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih t pt (by rw [t8]; exact down_one h8) (by omega) hd (by rw [tm, t6, t0])
    exact ⟨w, g, w1, by rw [w2, t6, t0], fun q hq => (w3 q hq).trans (tk q hq)⟩
theorem fill_x86 (E : Env) (s : State) (hp : s.pc = 0) (h : 8 * (s.r 8).toNat ≤ 2 ^ 64) :
    Reach (flx E) s 15 fun u => u.mem = filled s.mem (s.r 6) (s.r 0) 0 (s.r 8).toNat ∧ Keeps [8] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp; simp only at h ⊢
  cases hk : (r 8).toNat with
  | zero =>
    have z := is_zero hk
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · goes [z]
    exact ⟨rfl, (filled_none _ _ _ _).symm, by rest⟩
  | succ k =>
    have z := not_zero hk
    refine Reach.trans (P := fun u => u.r = r ∧ u.mem = m) (e := 5) ⟨?_, ?_, ?_⟩ fun t pt ⟨tr, tm⟩ => ?_
    rotate_left
    · iterate 2 refine Go.next rfl (by walks [z]; rfl) ?_
      exact .refl _
    · exact ⟨rfl, rfl, rfl⟩
    obtain ⟨w, g, w1, w2, w3⟩ := flx_down E (m := m) (n := k + 1) k t pt (by rw [tr]; exact hk) (by omega) (by omega) (by rw [tm, filled_none])
    exact ⟨w, g, w1, by rw [w2, tr], fun q hq => (w3 q hq).trans (by rw [tr])⟩

/-! ### AArch64 -/

theorem mva_up {m : W → BitVec 8} : ∀ (j k : Nat) (s : State), s.pc = 0x14 → (s.r 1).toNat = k → (s.r 4).toNat = k + j → 8 * (s.r 4).toNat ≤ (s.r 2 - s.r 3).toNat → s.mem = moved m (s.r 2) (s.r 3) 0 k →
    Reach mva s 60 fun u => u.mem = moved m (s.r 2) (s.r 3) 0 (s.r 4).toNat ∧ Keeps [0, 1, 4] s u := by
  intro j
  induction j with
  | zero =>
    intro k ⟨pc, r, v, fl, m'⟩ hp h0 h8 hd hm
    cases hp; simp only at h0 h8 hd hm ⊢; subst hm
    have c : (r 1).ult (r 4) = false := not_less (by omega)
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · goes [c]
    exact ⟨rfl, by rw [h8]; rfl, by rest⟩
  | succ j ih =>
    intro k ⟨pc, r, v, fl, m'⟩ hp h0 h8 hd hm
    cases hp; simp only at h0 h8 hd hm ⊢; subst hm
    have c : (r 1).ult (r 4) = true := is_less (by omega)
    have one : Reach mva ⟨0x14, r, v, fl, moved m (r 2) (r 3) 0 k⟩ 0x14 fun u => u.r 1 = r 1 + 1 ∧ u.r 2 = r 2 ∧ u.r 3 = r 3 ∧ u.r 4 = r 4 ∧ u.mem = moved m (r 2) (r 3) 0 (k + 1) ∧ ∀ q, q ∉ [0, 1, 4] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 6 refine Go.next rfl (by walks [c]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, moved_up (by omega) (at_up h0) (at_up h0), by rest⟩
    refine one.trans fun t pt ⟨t0, t6, t7, t8, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih (k + 1) t pt (by rw [t0]; exact up_one h0 (Nat.lt_succ_self k) (by omega)) (by rw [t8]; omega) (by rw [t6, t7, t8]; exact hd) (by rw [tm, t6, t7])
    exact ⟨w, g, w1, by rw [w2, t6, t7, t8], fun q hq => (w3 q hq).trans (tk q hq)⟩
theorem mva_down {m : W → BitVec 8} {n : Nat} : ∀ (k : Nat) (s : State), s.pc = 0x2c → (s.r 4).toNat = k + 1 → k < n → (s.r 2 - s.r 3).toNat + 8 * n ≤ 2 ^ 64 → s.mem = moved m (s.r 2) (s.r 3) (k + 1) n →
    Reach mva s 60 fun u => u.mem = moved m (s.r 2) (s.r 3) 0 n ∧ Keeps [0, 1, 4] s u := by
  intro k
  induction k with
  | zero =>
    intro ⟨pc, r, v, fl, m'⟩ hp h8 hk hd hm
    cases hp; simp only at h8 hd hm ⊢; subst hm
    have c := is_zero (down_one h8)
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · goes [c]
    exact ⟨rfl, moved_down hk hd (at_up (down_one h8)) (at_up (down_one h8)), by rest⟩
  | succ k ih =>
    intro ⟨pc, r, v, fl, m'⟩ hp h8 hk hd hm
    cases hp; simp only at h8 hd hm ⊢; subst hm
    have c := not_zero (down_one h8)
    have one : Reach mva ⟨0x2c, r, v, fl, moved m (r 2) (r 3) (k + 1 + 1) n⟩ 0x2c fun u => u.r 4 = r 4 - 1 ∧ u.r 2 = r 2 ∧ u.r 3 = r 3 ∧ u.mem = moved m (r 2) (r 3) (k + 1) n ∧ ∀ q, q ∉ [0, 1, 4] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 4 refine Go.next rfl (by walks [bne, c]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, moved_down hk hd (at_up (down_one h8)) (at_up (down_one h8)), by rest⟩
    refine one.trans fun t pt ⟨t8, t6, t7, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih t pt (by rw [t8]; exact down_one h8) (by omega) (by rw [t6, t7]; exact hd) (by rw [tm, t6, t7])
    exact ⟨w, g, w1, by rw [w2, t6, t7], fun q hq => (w3 q hq).trans (tk q hq)⟩
theorem move_arm (E : Env) (s : State) (hp : s.pc = 0) (h : 8 * (s.r 4).toNat ≤ (s.r 2 - s.r 3).toNat ∨ (s.r 2 - s.r 3).toNat + 8 * (s.r 4).toNat ≤ 2 ^ 64) :
    Reach mva s 60 fun u => u.mem = moved s.mem (s.r 2) (s.r 3) 0 (s.r 4).toNat ∧ Keeps [0, 1, 4] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp; simp only at h ⊢
  have t := third (r 2 - r 3)
  by_cases c : (r 2 - r 3).toNat / 8 < (r 4).toNat
  · have c' : ((r 2 - r 3) >>> 3).ult (r 4) = true := is_less (by rw [t]; exact c)
    obtain ⟨k, hk⟩ : ∃ k, (r 4).toNat = k + 1 := ⟨(r 4).toNat - 1, by omega⟩
    have one : Reach mva ⟨0, r, v, fl, m⟩ 0x2c fun u => u.r 2 = r 2 ∧ u.r 3 = r 3 ∧ u.r 4 = r 4 ∧ u.mem = m ∧ ∀ q, q ∉ [0, 1, 4] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 4 refine Go.next rfl (by walks [c']; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun t pt ⟨t6, t7, t8, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := mva_down (m := m) (n := (r 4).toNat) k t pt (by rw [t8]; exact hk) (by omega) (by rw [t6, t7]; omega) (by rw [tm, hk, moved_none])
    exact ⟨w, g, w1, by rw [w2, t6, t7], fun q hq => (w3 q hq).trans (tk q hq)⟩
  · have c' : ((r 2 - r 3) >>> 3).ult (r 4) = false := not_less (by rw [t]; exact c)
    have one : Reach mva ⟨0, r, v, fl, m⟩ 0x14 fun u => u.r 1 = 0 ∧ u.r 2 = r 2 ∧ u.r 3 = r 3 ∧ u.r 4 = r 4 ∧ u.mem = m ∧ ∀ q, q ∉ [0, 1, 4] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 5 refine Go.next rfl (by walks [c']; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun t pt ⟨t0, t6, t7, t8, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := mva_up (m := m) (r 4).toNat 0 t pt (by rw [t0]; rfl) (by rw [t8]; omega) (by rw [t6, t7, t8]; omega) (by rw [tm, moved_none])
    exact ⟨w, g, w1, by rw [w2, t6, t7, t8], fun q hq => (w3 q hq).trans (tk q hq)⟩

theorem fla_down {m : W → BitVec 8} {n : Nat} : ∀ (k : Nat) (s : State), s.pc = 0 → (s.r 4).toNat = k → k ≤ n → 8 * n ≤ 2 ^ 64 → s.mem = filled m (s.r 2) (s.r 0) k n →
    Reach fla s 16 fun u => u.mem = filled m (s.r 2) (s.r 0) 0 n ∧ Keeps [4] s u := by
  intro k
  induction k with
  | zero =>
    intro ⟨pc, r, v, fl, m'⟩ hp h8 hk hd hm
    cases hp; simp only at h8 hm ⊢; subst hm
    have c := is_zero h8
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · goes [c]
    exact ⟨rfl, rfl, by rest⟩
  | succ k ih =>
    intro ⟨pc, r, v, fl, m'⟩ hp h8 hk hd hm
    cases hp; simp only at h8 hm ⊢; subst hm
    have c := not_zero h8
    have one : Reach fla ⟨0, r, v, fl, filled m (r 2) (r 0) (k + 1) n⟩ 0 fun u => u.r 4 = r 4 - 1 ∧ u.r 2 = r 2 ∧ u.r 0 = r 0 ∧ u.mem = filled m (r 2) (r 0) k n ∧ ∀ q, q ∉ [4] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 4 refine Go.next rfl (by walks [c]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, filled_down hk hd (at_up (down_one h8)), by rest⟩
    refine one.trans fun t pt ⟨t8, t6, t0, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih t pt (by rw [t8]; exact down_one h8) (by omega) hd (by rw [tm, t6, t0])
    exact ⟨w, g, w1, by rw [w2, t6, t0], fun q hq => (w3 q hq).trans (tk q hq)⟩
theorem fill_arm (E : Env) (s : State) (hp : s.pc = 0) (h : 8 * (s.r 4).toNat ≤ 2 ^ 64) :
    Reach fla s 16 fun u => u.mem = filled s.mem (s.r 2) (s.r 0) 0 (s.r 4).toNat ∧ Keeps [4] s u :=
  fla_down _ s hp rfl (Nat.le_refl _) h (filled_none _ _ _ _).symm

/-! ### RISC-V: the addresses go on, not a number -/

theorem step_up {p a : W} {k : Nat} (h : a = p + BitVec.ofNat 64 (8 * k)) : a + 8 = p + BitVec.ofNat 64 (8 * (k + 1)) := by subst h; bv_omega
theorem step_down {p a : W} {k : Nat} (h : a = p + BitVec.ofNat 64 (8 * (k + 1))) : a + 0xfffffffffffffff8 = p + BitVec.ofNat 64 (8 * k) := by subst h; bv_omega

theorem mvr_up {m : W → BitVec 8} {y x : W} : ∀ (j k : Nat) (s : State), s.pc = 0xc → s.r 12 = y + BitVec.ofNat 64 (8 * k) → s.r 13 = x + BitVec.ofNat 64 (8 * k) → (s.r 14).toNat = j → 8 * (k + j) ≤ (y - x).toNat → s.mem = moved m y x 0 k →
    Reach mvr s 76 fun u => u.mem = moved m y x 0 (k + j) ∧ Keeps [10, 12, 13, 14] s u := by
  intro j
  induction j with
  | zero =>
    intro k ⟨pc, r, v, fl, m'⟩ hp hy hx h8 hd hm
    cases hp; simp only at hy hx h8 hm ⊢; subst hm
    have c := is_zero h8
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · goes [c]
    exact ⟨rfl, rfl, by rest⟩
  | succ j ih =>
    intro k ⟨pc, r, v, fl, m'⟩ hp hy hx h8 hd hm
    cases hp; simp only at hy hx h8 hm ⊢; subst hm
    have c := not_zero h8
    have one : Reach mvr ⟨0xc, r, v, fl, moved m y x 0 k⟩ 0xc fun u => u.r 12 = r 12 + 8 ∧ u.r 13 = r 13 + 8 ∧ u.r 14 = r 14 + 0xffffffffffffffff ∧ u.mem = moved m y x 0 (k + 1) ∧ ∀ q, q ∉ [10, 12, 13, 14] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [c]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, moved_up (by omega) hy hx, by rest⟩
    refine one.trans fun t pt ⟨ty, tx, tn, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih (k + 1) t pt (ty.trans (step_up hy)) (tx.trans (step_up hx)) (by rw [tn]; exact down_two h8) (by omega) tm
    exact ⟨w, g, w1, by rw [w2, show k + 1 + j = k + (j + 1) by omega], fun q hq => (w3 q hq).trans (tk q hq)⟩
theorem mvr_down {m : W → BitVec 8} {y x : W} {n : Nat} : ∀ (k : Nat) (s : State), s.pc = 0x34 → s.r 12 = y + BitVec.ofNat 64 (8 * (k + 1)) → s.r 13 = x + BitVec.ofNat 64 (8 * (k + 1)) → (s.r 14).toNat = k + 1 → k < n → (y - x).toNat + 8 * n ≤ 2 ^ 64 →
    s.mem = moved m y x (k + 1) n → Reach mvr s 76 fun u => u.mem = moved m y x 0 n ∧ Keeps [10, 12, 13, 14] s u := by
  intro k
  induction k with
  | zero =>
    intro ⟨pc, r, v, fl, m'⟩ hp hy hx h8 hk hd hm
    cases hp; simp only at hy hx h8 hm ⊢; subst hm
    have c := is_zero (down_two h8)
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · goes [c]
    exact ⟨rfl, moved_down hk hd (step_down hy) (step_down hx), by rest⟩
  | succ k ih =>
    intro ⟨pc, r, v, fl, m'⟩ hp hy hx h8 hk hd hm
    cases hp; simp only at hy hx h8 hm ⊢; subst hm
    have c := not_zero (down_two h8)
    have one : Reach mvr ⟨0x34, r, v, fl, moved m y x (k + 1 + 1) n⟩ 0x34 fun u => u.r 12 = r 12 + 0xfffffffffffffff8 ∧ u.r 13 = r 13 + 0xfffffffffffffff8 ∧ u.r 14 = r 14 + 0xffffffffffffffff ∧ u.mem = moved m y x (k + 1) n ∧ ∀ q, q ∉ [10, 12, 13, 14] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 6 refine Go.next rfl (by walks [bne, c]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, moved_down hk hd (step_down hy) (step_down hx), by rest⟩
    refine one.trans fun t pt ⟨ty, tx, tn, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih t pt (ty.trans (step_down hy)) (tx.trans (step_down hx)) (by rw [tn]; exact down_two h8) (by omega) hd tm
    exact ⟨w, g, w1, w2, fun q hq => (w3 q hq).trans (tk q hq)⟩
theorem move_rv (E : Env) (s : State) (hp : s.pc = 0) (h : 8 * (s.r 14).toNat ≤ (s.r 12 - s.r 13).toNat ∨ (s.r 12 - s.r 13).toNat + 8 * (s.r 14).toNat ≤ 2 ^ 64) :
    Reach mvr s 76 fun u => u.mem = moved s.mem (s.r 12) (s.r 13) 0 (s.r 14).toNat ∧ Keeps [10, 12, 13, 14] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp; simp only at h ⊢
  have t := third (r 12 - r 13)
  by_cases c : (r 12 - r 13).toNat / 8 < (r 14).toNat
  · have c' : ((r 12 - r 13) >>> 3).ult (r 14) = true := is_less (by rw [t]; exact c)
    obtain ⟨k, hk⟩ : ∃ k, (r 14).toNat = k + 1 := ⟨(r 14).toNat - 1, by omega⟩
    have one : Reach mvr ⟨0, r, v, fl, m⟩ 0x34 fun u => u.r 12 = r 12 + r 14 * 8 ∧ u.r 13 = r 13 + r 14 * 8 ∧ u.r 14 = r 14 ∧ u.mem = m ∧ ∀ q, q ∉ [10, 12, 13, 14] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 6 refine Go.next rfl (by walks [c']; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun t pt ⟨ty, tx, tn, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := mvr_down (m := m) (y := r 12) (x := r 13) (n := (r 14).toNat) k t pt (ty.trans (at_up hk)) (tx.trans (at_up hk)) (by rw [tn]; exact hk) (by omega) (by omega) (by rw [tm, hk, moved_none])
    exact ⟨w, g, w1, w2, fun q hq => (w3 q hq).trans (tk q hq)⟩
  · have c' : ((r 12 - r 13) >>> 3).ult (r 14) = false := not_less (by rw [t]; exact c)
    have one : Reach mvr ⟨0, r, v, fl, m⟩ 0xc fun u => u.r 12 = r 12 ∧ u.r 13 = r 13 ∧ u.r 14 = r 14 ∧ u.mem = m ∧ ∀ q, q ∉ [10, 12, 13, 14] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [c']; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun t pt ⟨ty, tx, tn, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := mvr_up (m := m) (y := r 12) (x := r 13) (r 14).toNat 0 t pt (by rw [ty]; simp) (by rw [tx]; simp) (by rw [tn]) (by omega) (by rw [tm, moved_none])
    exact ⟨w, g, w1, by rw [w2, Nat.zero_add], fun q hq => (w3 q hq).trans (tk q hq)⟩

theorem flr_up {m : W → BitVec 8} {y : W} : ∀ (j k : Nat) (s : State), s.pc = 0 → s.r 12 = y + BitVec.ofNat 64 (8 * k) → (s.r 14).toNat = j → 8 * (k + j) ≤ 2 ^ 64 → s.mem = filled m y (s.r 10) 0 k →
    Reach flr s 20 fun u => u.mem = filled m y (s.r 10) 0 (k + j) ∧ Keeps [12, 14] s u := by
  intro j
  induction j with
  | zero =>
    intro k ⟨pc, r, v, fl, m'⟩ hp hy h8 hd hm
    cases hp; simp only at hy h8 hm ⊢; subst hm
    have c := is_zero h8
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · goes [c]
    exact ⟨rfl, rfl, by rest⟩
  | succ j ih =>
    intro k ⟨pc, r, v, fl, m'⟩ hp hy h8 hd hm
    cases hp; simp only at hy h8 hm ⊢; subst hm
    have c := not_zero h8
    have one : Reach flr ⟨0, r, v, fl, filled m y (r 10) 0 k⟩ 0 fun u => u.r 12 = r 12 + 8 ∧ u.r 14 = r 14 + 0xffffffffffffffff ∧ u.r 10 = r 10 ∧ u.mem = filled m y (r 10) 0 (k + 1) ∧ ∀ q, q ∉ [12, 14] → u.r q = r q := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 5 refine Go.next rfl (by walks [c]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, filled_up (by omega) hy, by rest⟩
    refine one.trans fun t pt ⟨ty, tn, t0, tm, tk⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih (k + 1) t pt (ty.trans (step_up hy)) (by rw [tn]; exact down_two h8) (by omega) (by rw [tm, t0])
    exact ⟨w, g, w1, by rw [w2, t0, show k + 1 + j = k + (j + 1) by omega], fun q hq => (w3 q hq).trans (tk q hq)⟩
theorem fill_rv (E : Env) (s : State) (hp : s.pc = 0) (h : 8 * (s.r 14).toNat ≤ 2 ^ 64) :
    Reach flr s 20 fun u => u.mem = filled s.mem (s.r 12) (s.r 10) 0 (s.r 14).toNat ∧ Keeps [12, 14] s u := by
  have := flr_up (m := s.mem) (y := s.r 12) (s.r 14).toNat 0 s hp (by simp) rfl (by omega) (filled_none _ _ _ _).symm
  rwa [Nat.zero_add] at this
end Ki.Vec
