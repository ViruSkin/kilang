import Ki.Code.Lanes
/-! The loop of `dot` over i8, RISC-V: the instructions, then what they come to (`dot_i8_rv`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def i8r : Code := [
  (0x0, "13050000", fun s => s.keep 4 10 0),  -- li a0, 0
  (0x4, "93070000", fun s => s.keep 4 15 0),  -- li a5, 0
  (0x8, "63f2e702", fun s => (s.cmp 0 (s.r 15) (s.r 14)).jump 4 44 fun a b => !a.ult b),  -- bgeu a5, a4, 36
  (0xc, "b305f600", fun s => s.keep 4 11 (s.r 12 + s.r 15)),  -- add a1, a2, a5
  (0x10, "83850500", fun s => s.keep 4 11 ((s.mem (s.r 11)).signExtend 64)),  -- lb a1, 0(a1)
  (0x14, "3388f600", fun s => s.keep 4 16 (s.r 13 + s.r 15)),  -- add a6, a3, a5
  (0x18, "03080800", fun s => s.keep 4 16 ((s.mem (s.r 16)).signExtend 64)),  -- lb a6, 0(a6)
  (0x1c, "b3850503", fun s => s.keep 4 11 (s.r 11 * s.r 16)),  -- mul a1, a1, a6
  (0x20, "3b05b500", fun s => s.keep 4 10 ((low (s.r 10) + low (s.r 11)).signExtend 64)),  -- addw a0, a0, a1
  (0x24, "93871700", fun s => s.keep 4 15 (s.r 15 + 1)),  -- addi a5, a5, 1
  (0x28, "6ff01ffe", fun s => { s with pc := 8 })]  -- j -32

theorem i8r_bytes : i8r.fits 0 44 = true ∧ ((Ki.Code.ops.find? (·.name = "rv dot-i8")).map (·.code)) = some i8r.bytes := by decide +kernel

theorem i8r_tail : ∀ (q : Nat) (s : State) (i : Nat), s.pc = 0x8 → s.r 15 = BitVec.ofNat 64 i → (s.r 14).toNat = i + q →
    s.r 10 = (dot8 s.mem (s.r 12) (s.r 13) i).signExtend 64 →
    ∃ t, Go i8r s t ∧ t.pc = 44 ∧ Same [10, 11, 15, 16] s t ∧ t.r 10 = (dot8 s.mem (s.r 12) (s.r 13) (i + q)).signExtend 64 := by
  intro q
  induction q with
  | zero =>
    intro s i hp h9 h8 hs
    have e : s.r 15 = s.r 14 := by rw [h9]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, h8]; exact Nat.mod_eq_of_lt (by have := (s.r 14).isLt; omega)
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at e hs h9
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .step rfl ?_
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, State.keep, e, BitVec.ult], ⟨rfl, fun q hq => ?_⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [State.keep, State.cmp, State.jump, put, hq]
    · simp only [State.keep, State.cmp, State.jump, put_same, hs, Nat.add_zero]
  | succ q ih =>
    intro s i hp h9 h8 hs
    have hlt : (s.r 15).ult (s.r 14) = true := by
      have := (s.r 14).isLt
      rw [h9]; simp only [BitVec.ult, BitVec.toNat_ofNat, h8, decide_eq_true_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have one : ∃ t, Go i8r s t ∧ t.pc = 0x8 ∧ Same [10, 11, 15, 16] s t ∧ t.r 15 = BitVec.ofNat 64 (i + 1) ∧ t.r 10 = (dot8 s.mem (s.r 12) (s.r 13) (i + 1)).signExtend 64 := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      simp only at hlt hs h9
      refine ⟨?t1, ?g1, ?p1⟩
      case g1 =>
        refine .step rfl (.at 0xc (by simp [State.cmp, State.jump, hlt]) rfl ?_)
        refine .at 0x10 (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        refine .at 0x14 (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        refine .at 0x18 (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        refine .at 0x1c (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        refine .at 0x20 (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        refine .at 0x24 (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        refine .at 0x28 (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        exact .refl _
      refine ⟨rfl, ⟨rfl, fun q hq => ?_⟩, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        simp [State.keep, State.cmp, State.jump, put, hq]
      · simp only [State.keep, State.cmp, State.jump, put]
        simp [h9, BitVec.ofNat_add]
      · simp only [dot8, term, BitVec.ofNat_add]
        simp [State.keep, State.cmp, State.jump, put, low, h9, hs, low_sext, low_mul]
    obtain ⟨t, g, c, k, t9, t0⟩ := one
    have r6 := k.r 12 (by decide); have r7 := k.r 13 (by decide); have r8 := k.r 14 (by decide)
    obtain ⟨u, g', c', k', u0⟩ := ih t (i + 1) c t9 (by rw [r8, h8]; omega) (by rw [t0, k.mem, r6, r7])
    refine ⟨u, g.trans g', c', k.trans k', ?_⟩
    rw [u0, k.mem, r6, r7]; congr 2; omega

/-- The loop of `dot` over i8 on RISC-V, wherever it is run from: a2 and a3 hold where the elements of a and b begin, a4 how many there are. It comes to its end;
a0 is the sum of the products, in 32 bits with their sign; the memory is as it was, and all registers but a0, a1, a5, a6. -/
theorem dot_i8_rv (s : State) (hp : s.pc = 0) :
    ∃ t, Go i8r s t ∧ t.pc = 44 ∧ t.r 10 = (dot8 s.mem (s.r 12) (s.r 13) (s.r 14).toNat).signExtend 64 ∧ t.mem = s.mem ∧ ∀ q, q ∉ [10, 11, 15, 16] → t.r q = s.r q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  obtain ⟨t, g, c, k, h⟩ := i8r_tail (r 14).toNat ⟨8, put (put r 10 0) 15 0, v, fl, m⟩ 0 rfl rfl (by simp [put]) rfl
  refine ⟨t, .step rfl (.step rfl g), c, ?_, k.mem, fun q hq => ?_⟩
  · rw [h, Nat.zero_add]; rfl
  · rw [k.r q hq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [put, hq]

end Ki.Vec
