import Ki.Code.Lanes
/-! The loop of `dot` over i8, AArch64: the instructions, then what they come to (`dot_i8_arm`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def i8a : Code := [
  (0x0, "86ec7c92", fun s => s.keep 4 6 (s.r 4 &&& 0xfffffffffffffff0)),  -- and x6, x4, #0xfffffffffffffff0
  (0x4, "631c236e", fun s => s.vec 4 3 0),  -- eor v3.16b, v3.16b, v3.16b
  (0x8, "050080d2", fun s => s.keep 4 5 0),  -- mov x5, #0
  (0xc, "bf0006eb", fun s => s.cmp 4 (s.r 5) (s.r 6)),  -- cmp x5, x6
  (0x10, "22010054", fun s => s.jump 4 52 fun a b => !a.ult b),  -- b.hs #36
  (0x14, "4068e53c", fun s => s.vec 4 0 (mk 8 16 fun i => s.mem (s.r 2 + s.r 5 + BitVec.ofNat 64 i))),  -- ldr q0, [x2, x5]
  (0x18, "6168e53c", fun s => s.vec 4 1 (mk 8 16 fun i => s.mem (s.r 3 + s.r 5 + BitVec.ofNat 64 i))),  -- ldr q1, [x3, x5]
  (0x1c, "04c0210e", fun s => s.vec 4 4 (mk 16 8 fun i => (lane 8 (s.v 0) (i)).signExtend 16 * (lane 8 (s.v 1) (i)).signExtend 16)),  -- smull v4.8h, v0.8b, v1.8b
  (0x20, "05c0214e", fun s => s.vec 4 5 (mk 16 8 fun i => (lane 8 (s.v 0) (8 + i)).signExtend 16 * (lane 8 (s.v 1) (8 + i)).signExtend 16)),  -- smull2 v5.8h, v0.16b, v1.16b
  (0x24, "8368604e", fun s => s.vec 4 3 (mk 32 4 fun i => lane 32 (s.v 3) i + ((lane 16 (s.v 4) (2 * i)).signExtend 32 + (lane 16 (s.v 4) (2 * i + 1)).signExtend 32))),  -- sadalp v3.4s, v4.8h
  (0x28, "a368604e", fun s => s.vec 4 3 (mk 32 4 fun i => lane 32 (s.v 3) i + ((lane 16 (s.v 5) (2 * i)).signExtend 32 + (lane 16 (s.v 5) (2 * i + 1)).signExtend 32))),  -- sadalp v3.4s, v5.8h
  (0x2c, "a5400091", fun s => s.keep 4 5 (s.r 5 + 16)),  -- add x5, x5, #16
  (0x30, "f7ffff17", fun s => { s with pc := 12 }),  -- b #-36
  (0x34, "63b8b14e", fun s => s.vec 4 3 (mk 32 1 fun _ => lane 32 (s.v 3) 0 + lane 32 (s.v 3) 1 + lane 32 (s.v 3) 2 + lane 32 (s.v 3) 3)),  -- addv s3, v3.4s
  (0x38, "6000261e", fun s => s.keep 4 0 (wide (lane 32 (s.v 3) 0))),  -- fmov w0, s3
  (0x3c, "bf0004eb", fun s => s.cmp 4 (s.r 5) (s.r 4)),  -- cmp x5, x4
  (0x40, "c2000054", fun s => s.jump 4 88 fun a b => !a.ult b),  -- b.hs #24
  (0x44, "4168e538", fun s => s.keep 4 1 (wide ((s.mem (s.r 2 + s.r 5)).signExtend 32))),  -- ldrsb w1, [x2, x5]
  (0x48, "6768e538", fun s => s.keep 4 7 (wide ((s.mem (s.r 3 + s.r 5)).signExtend 32))),  -- ldrsb w7, [x3, x5]
  (0x4c, "2000071b", fun s => s.keep 4 0 (wide (low (s.r 0) + low (s.r 1) * low (s.r 7)))),  -- madd w0, w1, w7, w0
  (0x50, "a5040091", fun s => s.keep 4 5 (s.r 5 + 1)),  -- add x5, x5, #1
  (0x54, "faffff17", fun s => { s with pc := 60 }),  -- b #-24
  (0x58, "007c4093", fun s => s.keep 4 0 ((low (s.r 0)).signExtend 64))]  -- sxtw x0, w0

theorem i8a_bytes : i8a.fits 0 92 = true ∧ ((Ki.Code.ops.find? (·.name = "arm dot-i8")).map (·.code)) = some i8a.bytes := by decide +kernel

theorem i8a_round (s : State) (i : Nat) (hp : s.pc = 0x14) (hi : s.r 5 = BitVec.ofNat 64 i) :
    ∃ t, Go i8a s t ∧ t.pc = 0xc ∧ t.r 5 = BitVec.ofNat 64 (i + 16) ∧ t.r 6 = s.r 6 ∧ Same [0, 1, 5, 6, 7] s t ∧ ∀ k < 4, lane 32 (t.v 3) k = lane 32 (s.v 3) k +
      (term s.mem (s.r 2) (s.r 3) (i + 2 * k) + term s.mem (s.r 2) (s.r 3) (i + (2 * k + 1))) +
      (term s.mem (s.r 2) (s.r 3) (i + (8 + 2 * k)) + term s.mem (s.r 2) (s.r 3) (i + (8 + (2 * k + 1)))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 8 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, ?_, rfl, ⟨rfl, fun q hq => ?_⟩, fun k hk => ?_⟩
  · simp only [State.keep, State.vec, put_same, hi, BitVec.ofNat_add]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.keep, State.cmp, State.jump, State.vec, put, hq]
  · simp (disch := omega) only [State.vec, State.keep, put_same, put_other, lane_mk, mul_8, term, hi, BitVec.ofNat_add, BitVec.add_assoc, ne_eq]

theorem i8a_loop : ∀ (q : Nat) (s : State) (i : Nat), s.pc = 0xc → s.r 5 = BitVec.ofNat 64 i → s.r 6  = BitVec.ofNat 64 (i + 16 * q) → i + 16 * q < 2 ^ 64 →
    hsum (s.v 3) 4 = dot8 s.mem (s.r 2) (s.r 3) i →
    ∃ t, Go i8a s t ∧ t.pc = 0x34 ∧ t.r 5 = BitVec.ofNat 64 (i + 16 * q) ∧ Same [0, 1, 5, 6, 7] s t ∧ hsum (t.v 3) 4 = dot8 s.mem (s.r 2) (s.r 3) (i + 16 * q) := by
  intro q
  induction q with
  | zero =>
    intro s i hp h9 h10 _ hs
    refine ⟨?t, ?g, ?p⟩
    case g =>
      refine .at 0xc hp rfl (.at 0x10 (by simp [State.cmp, hp]) rfl ?_)
      exact .refl _
    refine ⟨?_, h9, ⟨rfl, fun _ _ => rfl⟩, hs⟩
    simp [State.cmp, State.jump, h9, h10, BitVec.ult]
  | succ q ih =>
    intro s i hp h9 h10 hn hs
    obtain ⟨t, g, p1, p2, p3, p4, p5⟩ := i8a_round (((s.cmp 4 (s.r 5) (s.r 6))).jump 4 52 fun a b => !a.ult b) i
      (by simp [State.cmp, State.jump, h9, h10, hp, ult_ofNat (show i < 2 ^ 64 by omega) hn]) h9
    have p4 : Same [0, 1, 5, 6, 7] s t := ⟨p4.mem, p4.r⟩
    have r6 := p4.r 2 (by decide); have r7 := p4.r 3 (by decide)
    obtain ⟨u, g', q1, q2, q3, q4⟩ := ih t (i + 16) p1 p2 (by rw [p3]; show s.r 6  = _; rw [h10]; congr 1; omega) (by omega) (by
      rw [p4.mem, r6, r7, dot8_add, ← hs]
      simp (disch := omega) only [hsum, part, p5]
      show _ = _
      simp only [State.jump, State.cmp]
      generalize term s.mem (s.r 2) (s.r 3) = f
      generalize s.v 3 = v
      simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, BitVec.zero_add]
      ac_rfl)
    refine ⟨u, .trans (.at 0xc hp rfl (.at 0x10 (by simp [State.cmp, hp]) rfl g)) g', q1, ?_, p4.trans q3, ?_⟩
    · rw [q2]; congr 1; omega
    · rw [q4, p4.mem, r6, r7]; congr 1; omega

theorem i8a_tail : ∀ (q : Nat) (s : State) (i : Nat), s.pc = 0x3c → s.r 5 = BitVec.ofNat 64 i → (s.r 4).toNat = i + q →
    low (s.r 0) = dot8 s.mem (s.r 2) (s.r 3) i →
    ∃ t, Go i8a s t ∧ t.pc = 92 ∧ Same [0, 1, 5, 6, 7] s t ∧ t.r 0 = (dot8 s.mem (s.r 2) (s.r 3) (i + q)).signExtend 64 := by
  intro q
  induction q with
  | zero =>
    intro s i hp h9 h8 hs
    have e : s.r 5 = s.r 4 := by rw [h9]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, h8]; exact Nat.mod_eq_of_lt (by have := (s.r 4).isLt; omega)
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at e hs h9
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .step rfl (.step rfl (.at 0x58 (by simp [State.cmp, State.jump, e, BitVec.ult]) rfl ?_))
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, State.keep, e, BitVec.ult], ⟨rfl, fun q hq => ?_⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [State.keep, State.cmp, State.jump, put, hq]
    · simp only [State.keep, State.cmp, State.jump, put_same, hs, Nat.add_zero]
  | succ q ih =>
    intro s i hp h9 h8 hs
    have hlt : (s.r 5).ult (s.r 4) = true := by
      have := (s.r 4).isLt
      rw [h9]; simp only [BitVec.ult, BitVec.toNat_ofNat, h8, decide_eq_true_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have one : ∃ t, Go i8a s t ∧ t.pc = 0x3c ∧ Same [0, 1, 5, 6, 7] s t ∧ t.r 5 = BitVec.ofNat 64 (i + 1) ∧ low (t.r 0) = dot8 s.mem (s.r 2) (s.r 3) (i + 1) := by
      obtain ⟨pc, r, v, fl, m⟩ := s
      cases hp
      simp only at hlt hs h9
      refine ⟨?t1, ?g1, ?p1⟩
      case g1 =>
        refine .step rfl (.step rfl (.at 0x44 (by simp [State.cmp, State.jump, hlt]) rfl ?_))
        refine .at 0x48 (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        refine .at 0x4c (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        refine .at 0x50 (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        refine .at 0x54 (by simp [State.cmp, State.jump, State.keep, hlt]) rfl ?_
        exact .refl _
      refine ⟨rfl, ⟨rfl, fun q hq => ?_⟩, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        simp [State.keep, State.cmp, State.jump, put, hq]
      · simp only [State.keep, State.cmp, State.jump, put]
        simp [h9, BitVec.ofNat_add]
      · simp only [dot8, ← hs, term, BitVec.ofNat_add]
        simp [State.keep, State.cmp, State.jump, put, low, wide, h9]
    obtain ⟨t, g, c, k, t9, t0⟩ := one
    have r6 := k.r 2 (by decide); have r7 := k.r 3 (by decide); have r8 := k.r 4 (by decide)
    obtain ⟨u, g', c', k', u0⟩ := ih t (i + 1) c t9 (by rw [r8, h8]; omega) (by rw [t0, k.mem, r6, r7])
    refine ⟨u, g.trans g', c', k.trans k', ?_⟩
    rw [u0, k.mem, r6, r7]; congr 2; omega

/-- The loop of `dot` over i8 on AArch64, wherever it is run from: x2 and x3 hold where the elements of a and b begin, x4 how many there are. It comes to its end;
x0 is the sum of the products, in 32 bits with their sign; the memory is as it was, and all registers but x0, x1, x5, x6, x7 and the vectors. -/
theorem dot_i8_arm (s : State) (hp : s.pc = 0) :
    ∃ t, Go i8a s t ∧ t.pc = 92 ∧ t.r 0 = (dot8 s.mem (s.r 2) (s.r 3) (s.r 4).toNat).signExtend 64 ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 1, 5, 6, 7] → t.r q = s.r q := by
  have first : ∃ t, Go i8a s t ∧ t.pc = 0xc ∧ Same [0, 1, 5, 6, 7] s t ∧ t.r 5 = BitVec.ofNat 64 0 ∧ t.r 6 = BitVec.ofNat 64 (0 + 16 * ((s.r 4).toNat / 16)) ∧ hsum (t.v 3) 4 = 0 := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?t, ?g, ?p⟩
    case g =>
      iterate 3 refine .step rfl ?_
      exact .refl _
    refine ⟨rfl, ⟨rfl, fun q hq => ?_⟩, rfl, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [State.keep, State.vec, put, hq]
    · show r 4 &&& _ = _
      rw [mask (r 4) _ 4 (by decide)]
      congr 1
      dsimp only
      omega
    · simp only [State.keep, State.vec, put_same, hsum, lane_zero]
      rfl
  have hlt := (s.r 4).isLt
  obtain ⟨t, g, c, k, t5, t6, t3⟩ := first
  obtain ⟨u, g1, c1, u5, k1, u3⟩ := i8a_loop _ t 0 c t5 t6 (by omega) (by rw [t3]; rfl)
  have add : ∃ w, Go i8a u w ∧ w.pc = 0x3c ∧ Same [0, 1, 5, 6, 7] u w ∧ w.r 5 = u.r 5 ∧ low (w.r 0) = hsum (u.v 3) 4 := by
    obtain ⟨pc, r, v, fl, m⟩ := u
    cases c1
    refine ⟨?t2, ?g2, ?p2⟩
    case g2 =>
      iterate 2 refine .step rfl ?_
      exact .refl _
    refine ⟨rfl, ⟨rfl, fun q hq => ?_⟩, rfl, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [State.keep, State.vec, put, hq]
    · simp (disch := omega) only [State.keep, State.vec, put_same, wide, low, lane_mk, hsum, BitVec.zero_add, low_wide]
      rw [show (0 : BitVec 32) + lane 32 (v 3) 0 = lane 32 (v 3) 0 from BitVec.zero_add _]
  obtain ⟨w, g2, c2, k2, w5, w0⟩ := add
  have k3 := (k.trans k1).trans k2
  obtain ⟨z, g3, c3, k4, z0⟩ := i8a_tail ((s.r 4).toNat - 16 * ((s.r 4).toNat / 16)) w (0 + 16 * ((s.r 4).toNat / 16)) c2 (by rw [w5, u5]) (by rw [k3.r 4 (by decide)]; omega)
    (by rw [w0, u3, k3.mem, k3.r 2 (by decide), k3.r 3 (by decide), k.mem, k.r 2 (by decide), k.r 3 (by decide)])
  have k5 := k3.trans k4
  refine ⟨z, ((g.trans g1).trans g2).trans g3, c3, ?_, k5.mem, k5.r⟩
  rw [z0, k3.mem, k3.r 2 (by decide), k3.r 3 (by decide)]; congr 2; omega

end Ki.Vec
