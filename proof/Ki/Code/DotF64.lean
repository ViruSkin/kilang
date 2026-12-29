import Ki.Code.Lanes
/-! The loop of `dot` over f64, x86-64: the instructions, then what they come to (`dot_f64_x86`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def f64x (E : Env) : Code := [
  (0x0, "4d89c1", fun s => s.keep 3 9 (s.r 8)),  -- mov r9,r8
  (0x3, "4983e1f8", fun s => s.set 4 9 (s.r 9 &&& 0xfffffffffffffff8)),  -- and r9,0xfffffffffffffff8
  (0x7, "0f57c0", fun s => s.sse 3 0 0),  -- xorps xmm0,xmm0
  (0xa, "0f57c9", fun s => s.sse 3 1 0),  -- xorps xmm1,xmm1
  (0xd, "0f57d2", fun s => s.sse 3 2 0),  -- xorps xmm2,xmm2
  (0x10, "0f57db", fun s => s.sse 3 3 0),  -- xorps xmm3,xmm3
  (0x13, "31c0", fun s => s.set 2 0 0),  -- xor eax,eax
  (0x15, "4c39c8", fun s => s.cmp 3 (s.r 0) (s.r 9)),  -- cmp rax,r9
  (0x18, "7354", fun s => s.jump 2 110 fun a b => !a.ult b),  -- jae 0x6e
  (0x1a, "660f1024c6", fun s => s.sse 5 4 (mk 64 2 fun i => ld s.mem (s.r 6 + s.r 0 * 8 + BitVec.ofNat 64 (8 * i)) 8)),  -- movupd xmm4,XMMWORD PTR [rsi+rax*8]
  (0x1f, "660f102cc7", fun s => s.sse 5 5 (mk 64 2 fun i => ld s.mem (s.r 7 + s.r 0 * 8 + BitVec.ofNat 64 (8 * i)) 8)),  -- movupd xmm5,XMMWORD PTR [rdi+rax*8]
  (0x24, "660f59e5", fun s => s.sse 4 4 (mk 64 2 fun i => E.mul64 (lane 64 (s.v 4) i) (lane 64 (s.v 5) i))),  -- mulpd xmm4,xmm5
  (0x28, "660f58c4", fun s => s.sse 4 0 (mk 64 2 fun i => E.add64 (lane 64 (s.v 0) i) (lane 64 (s.v 4) i))),  -- addpd xmm0,xmm4
  (0x2c, "660f1064c610", fun s => s.sse 6 4 (mk 64 2 fun i => ld s.mem (s.r 6 + s.r 0 * 8 + 0x10 + BitVec.ofNat 64 (8 * i)) 8)),  -- movupd xmm4,XMMWORD PTR [rsi+rax*8+0x10]
  (0x32, "660f106cc710", fun s => s.sse 6 5 (mk 64 2 fun i => ld s.mem (s.r 7 + s.r 0 * 8 + 0x10 + BitVec.ofNat 64 (8 * i)) 8)),  -- movupd xmm5,XMMWORD PTR [rdi+rax*8+0x10]
  (0x38, "660f59e5", fun s => s.sse 4 4 (mk 64 2 fun i => E.mul64 (lane 64 (s.v 4) i) (lane 64 (s.v 5) i))),  -- mulpd xmm4,xmm5
  (0x3c, "660f58cc", fun s => s.sse 4 1 (mk 64 2 fun i => E.add64 (lane 64 (s.v 1) i) (lane 64 (s.v 4) i))),  -- addpd xmm1,xmm4
  (0x40, "660f1064c620", fun s => s.sse 6 4 (mk 64 2 fun i => ld s.mem (s.r 6 + s.r 0 * 8 + 0x20 + BitVec.ofNat 64 (8 * i)) 8)),  -- movupd xmm4,XMMWORD PTR [rsi+rax*8+0x20]
  (0x46, "660f106cc720", fun s => s.sse 6 5 (mk 64 2 fun i => ld s.mem (s.r 7 + s.r 0 * 8 + 0x20 + BitVec.ofNat 64 (8 * i)) 8)),  -- movupd xmm5,XMMWORD PTR [rdi+rax*8+0x20]
  (0x4c, "660f59e5", fun s => s.sse 4 4 (mk 64 2 fun i => E.mul64 (lane 64 (s.v 4) i) (lane 64 (s.v 5) i))),  -- mulpd xmm4,xmm5
  (0x50, "660f58d4", fun s => s.sse 4 2 (mk 64 2 fun i => E.add64 (lane 64 (s.v 2) i) (lane 64 (s.v 4) i))),  -- addpd xmm2,xmm4
  (0x54, "660f1064c630", fun s => s.sse 6 4 (mk 64 2 fun i => ld s.mem (s.r 6 + s.r 0 * 8 + 0x30 + BitVec.ofNat 64 (8 * i)) 8)),  -- movupd xmm4,XMMWORD PTR [rsi+rax*8+0x30]
  (0x5a, "660f106cc730", fun s => s.sse 6 5 (mk 64 2 fun i => ld s.mem (s.r 7 + s.r 0 * 8 + 0x30 + BitVec.ofNat 64 (8 * i)) 8)),  -- movupd xmm5,XMMWORD PTR [rdi+rax*8+0x30]
  (0x60, "660f59e5", fun s => s.sse 4 4 (mk 64 2 fun i => E.mul64 (lane 64 (s.v 4) i) (lane 64 (s.v 5) i))),  -- mulpd xmm4,xmm5
  (0x64, "660f58dc", fun s => s.sse 4 3 (mk 64 2 fun i => E.add64 (lane 64 (s.v 3) i) (lane 64 (s.v 4) i))),  -- addpd xmm3,xmm4
  (0x68, "4883c008", fun s => s.set 4 0 (s.r 0 + 0x8)),  -- add rax,0x8
  (0x6c, "eba7", fun s => { s with pc := 21 }),  -- jmp 0x15
  (0x6e, "660f58c2", fun s => s.sse 4 0 (mk 64 2 fun i => E.add64 (lane 64 (s.v 0) i) (lane 64 (s.v 2) i))),  -- addpd xmm0,xmm2
  (0x72, "660f58cb", fun s => s.sse 4 1 (mk 64 2 fun i => E.add64 (lane 64 (s.v 1) i) (lane 64 (s.v 3) i))),  -- addpd xmm1,xmm3
  (0x76, "660f58c1", fun s => s.sse 4 0 (mk 64 2 fun i => E.add64 (lane 64 (s.v 0) i) (lane 64 (s.v 1) i))),  -- addpd xmm0,xmm1
  (0x7a, "660f28c8", fun s => s.sse 4 1 (s.v 0)),  -- movapd xmm1,xmm0
  (0x7e, "660f15c9", fun s => s.sse 4 1 (mk 64 2 fun _ => lane 64 (s.v 1) 1)),  -- unpckhpd xmm1,xmm1
  (0x82, "f20f58c1", fun s => s.sse 4 0 (mk 64 2 fun i => if i = 0 then E.add64 (lane 64 (s.v 0) 0) (lane 64 (s.v 1) 0) else lane 64 (s.v 0) i)),  -- addsd xmm0,xmm1
  (0x86, "4c39c0", fun s => s.cmp 3 (s.r 0) (s.r 8)),  -- cmp rax,r8
  (0x89, "7313", fun s => s.jump 2 158 fun a b => !a.ult b),  -- jae 0x9e
  (0x8b, "f20f1024c6", fun s => s.sse 5 4 (mk 64 1 fun _ => ld s.mem (s.r 6 + s.r 0 * 8) 8)),  -- movsd xmm4,QWORD PTR [rsi+rax*8]
  (0x90, "f20f5924c7", fun s => s.sse 5 4 (mk 64 2 fun i => if i = 0 then E.mul64 (lane 64 (s.v 4) 0) (ld s.mem (s.r 7 + s.r 0 * 8) 8) else lane 64 (s.v 4) i)),  -- mulsd xmm4,QWORD PTR [rdi+rax*8]
  (0x95, "f20f58c4", fun s => s.sse 4 0 (mk 64 2 fun i => if i = 0 then E.add64 (lane 64 (s.v 0) 0) (lane 64 (s.v 4) 0) else lane 64 (s.v 0) i)),  -- addsd xmm0,xmm4
  (0x99, "48ffc0", fun s => s.set 3 0 (s.r 0 + 1)),  -- inc rax
  (0x9c, "ebe8", fun s => { s with pc := 134 }),  -- jmp 0x86
  (0x9e, "66480f7ec0", fun s => s.keep 5 0 (lane 64 (s.v 0) 0))]  -- movq rax,xmm0

theorem f64x_bytes (E : Env) : (f64x E).fits 0 163 = true ∧ ((Ki.Code.ops.find? (·.name = "dot-f64")).map (·.code)) = some (f64x E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "dot-f64")).map (·.code)) = some (f64x ⟨fun _ _ _ => 0, fun a _ => a, fun a _ => a, fun a _ => a, fun a _ => a⟩).bytes)

/-- Where lane k of the sum is kept. -/
def f64x_acc (s : State) (k : Nat) : BitVec 64 := lane 64 (s.v (k / 2)) (k % 2)

theorem f64x_b0 (E : Env) (s : State) (q : Nat) (hi : s.r 0 = BitVec.ofNat 64 (8 * q)) (hp : s.pc = 0x1a) : ∃ t, Go (f64x E) s t ∧ t.pc = 0x2c ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 2, lane 64 (t.v 0) k = E.add64 (lane 64 (s.v 0) k) (E.mul64 (elem64 s.mem (s.r 6) (8 * q + (0 + k))) (elem64 s.mem (s.r 7) (8 * q + (0 + k))))) ∧ ∀ q < 8, q ≠ 0 → q < 4 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 h3 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

theorem f64x_b1 (E : Env) (s : State) (q : Nat) (hi : s.r 0 = BitVec.ofNat 64 (8 * q)) (hp : s.pc = 0x2c) : ∃ t, Go (f64x E) s t ∧ t.pc = 0x40 ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 2, lane 64 (t.v 1) k = E.add64 (lane 64 (s.v 1) k) (E.mul64 (elem64 s.mem (s.r 6) (8 * q + (2 + k))) (elem64 s.mem (s.r 7) (8 * q + (2 + k))))) ∧ ∀ q < 8, q ≠ 1 → q < 4 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 h3 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

theorem f64x_b2 (E : Env) (s : State) (q : Nat) (hi : s.r 0 = BitVec.ofNat 64 (8 * q)) (hp : s.pc = 0x40) : ∃ t, Go (f64x E) s t ∧ t.pc = 0x54 ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 2, lane 64 (t.v 2) k = E.add64 (lane 64 (s.v 2) k) (E.mul64 (elem64 s.mem (s.r 6) (8 * q + (4 + k))) (elem64 s.mem (s.r 7) (8 * q + (4 + k))))) ∧ ∀ q < 8, q ≠ 2 → q < 4 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 h3 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

theorem f64x_b3 (E : Env) (s : State) (q : Nat) (hi : s.r 0 = BitVec.ofNat 64 (8 * q)) (hp : s.pc = 0x54) : ∃ t, Go (f64x E) s t ∧ t.pc = 0x68 ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 2, lane 64 (t.v 3) k = E.add64 (lane 64 (s.v 3) k) (E.mul64 (elem64 s.mem (s.r 6) (8 * q + (6 + k))) (elem64 s.mem (s.r 7) (8 * q + (6 + k))))) ∧ ∀ q < 8, q ≠ 3 → q < 4 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 h3 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

/-- After q rounds of the first loop, begun from s. -/
structure f64x_I (E : Env) (s : State) (q : Nat) (u : State) : Prop where
  pc : u.pc = 0x15
  cnt : u.r 0 = BitVec.ofNat 64 (8 * q)
  lim : u.r 9 = BitVec.ofNat 64 (8 * ((s.r 8).toNat / 8))
  a : u.r 6 = s.r 6
  b : u.r 7 = s.r 7
  same : Same [0, 9] s u
  acc : ∀ k < 8, f64x_acc u k = lanes E.add64 0 (fun j => E.mul64 (elem64 s.mem (s.r 6) j) (elem64 s.mem (s.r 7) j)) 8 k q

theorem f64x_first (E : Env) (s : State) (hp : s.pc = 0) : ∃ t, Go (f64x E) s t ∧ f64x_I E s 0 t := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 7 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, ?_, ?_, ?_, ⟨rfl, fun q hq => ?_⟩, fun k hk => ?_⟩
  · show r 8 &&& _ = _
    rw [mask (r 8) _ 3 (by decide)]
    congr 1
    dsimp only
    omega
  · rfl
  · rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.sse, State.vec, State.cmp, State.jump, put, hq]
  · have : k / 2 = 0 ∨ k / 2 = 1 ∨ k / 2 = 2 ∨ k / 2 = 3 := by omega
    have : k % 2 < 2 := by omega
    unfold f64x_acc
    rcases ‹k / 2 = 0 ∨ _› with e | e | e | e <;> rw [e] <;> simp (disch := omega) only [↓sse_v, ↓lane_sse', ↓set_v, lane_zero, lanes, State.keep]

theorem f64x_loop (E : Env) (s : State) (q : Nat) (u : State) (hq : q < (s.r 8).toNat / 8) (h : f64x_I E s q u) : ∃ t, Go (f64x E) u t ∧ f64x_I E s (q + 1) t := by
  have hn := (s.r 8).isLt
  have enter : ∃ t, Go (f64x E) u t ∧ t.pc = 0x1a ∧ t.r = u.r ∧ t.v = u.v ∧ t.mem = u.mem := by
    have hlt : (u.r 0).ult (u.r 9) = true := by rw [h.cnt, h.lim, ult_ofNat (by omega) (by omega)]; simp; omega
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .at 0x15 h.pc rfl (.at 0x18 (by simp [State.cmp, h.pc]) rfl ?_)
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, hlt, h.pc], rfl, rfl, rfl⟩
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := enter
  have c0 : t0.r 0 = BitVec.ofNat 64 (8 * q) := by rw [r0, h.cnt]
  obtain ⟨t1, g1, p1, r1, m1, a1, k1⟩ := f64x_b0 E t0 q c0 p0
  have c1 : t1.r 0 = BitVec.ofNat 64 (8 * q) := by rw [r1, c0]
  obtain ⟨t2, g2, p2, r2, m2, a2, k2⟩ := f64x_b1 E t1 q c1 p1
  have c2 : t2.r 0 = BitVec.ofNat 64 (8 * q) := by rw [r2, c1]
  obtain ⟨t3, g3, p3, r3, m3, a3, k3⟩ := f64x_b2 E t2 q c2 p2
  have c3 : t3.r 0 = BitVec.ofNat 64 (8 * q) := by rw [r3, c2]
  obtain ⟨t4, g4, p4, r4, m4, a4, k4⟩ := f64x_b3 E t3 q c3 p3
  have c4 : t4.r 0 = BitVec.ofNat 64 (8 * q) := by rw [r4, c3]
  have m4 := (((m4.trans m3).trans m2).trans m1).trans m0
  have r4 := (((r4.trans r3).trans r2).trans r1).trans r0
  refine ⟨?t9, ?g9, ?p9⟩
  case g9 =>
    refine (((g0.trans g1).trans g2).trans g3).trans (g4.trans (.at 0x68 p4 rfl (.at 0x6c (by simp [State.set, p4]) rfl ?_)))
    exact .refl _
  refine ⟨rfl, ?_, ?_, ?_, ?_, h.same.trans ⟨m4, fun q hq => ?_⟩, fun k hk => ?_⟩
  · show t4.r 0 + 8 = _
    rw [c4]; bv_omega
  · simp (disch := omega) only [State.set, put_other, r4, h.lim, ne_eq]
  · simp (disch := omega) only [State.set, put_other, r4, h.a, ne_eq]
  · simp (disch := omega) only [State.set, put_other, r4, h.b, ne_eq]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, put, hq, r4]
  · have hk' := h.acc k hk
    simp only [f64x_acc, lanes, State.set] at hk' ⊢
    rw [← hk', ← v0]
    have e1 : ∀ j, elem64 t0.mem (t0.r 6) j = elem64 s.mem (s.r 6) j := fun j => by rw [m0, r0, h.a, h.same.mem]
    have e2 : ∀ j, elem64 t0.mem (t0.r 7) j = elem64 s.mem (s.r 7) j := fun j => by rw [m0, r0, h.b, h.same.mem]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [Nat.reduceDiv, Nat.reduceMod, k1, k2, k3, k4, a1, a2, a3, a4, m1, m2, m3, r1, r2, r3, e1, e2, ne_eq, Nat.reduceAdd, Nat.add_zero]

theorem f64x_leave (E : Env) (s u : State) (h : f64x_I E s ((s.r 8).toNat / 8) u) : ∃ t, Go (f64x E) u t ∧ t.pc = 0x6e ∧ t.r = u.r ∧ t.v = u.v ∧ t.mem = u.mem := by
  have hlt : (u.r 0).ult (u.r 9) = false := by rw [h.cnt, h.lim]; simp [BitVec.ult]
  refine ⟨?t0, ?g0, ?p0⟩
  case g0 =>
    refine .at 0x15 h.pc rfl (.at 0x18 (by simp [State.cmp, h.pc]) rfl ?_)
    exact .refl _
  refine ⟨by simp [State.cmp, State.jump, hlt, h.pc], rfl, rfl, rfl⟩

theorem f64x_sum (E : Env) (s : State) (hp : s.pc = 0x6e) : ∃ t, Go (f64x E) s t ∧ t.pc = 0x86 ∧ t.r = s.r ∧ t.mem = s.mem ∧
    lane 64 (t.v 0) 0 = E.add64 (E.add64 (E.add64 (f64x_acc s 0) (f64x_acc s 4)) (E.add64 (f64x_acc s 2) (f64x_acc s 6))) (E.add64 (E.add64 (f64x_acc s 1) (f64x_acc s 5)) (E.add64 (f64x_acc s 3) (f64x_acc s 7))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, f64x_acc, ne_eq, ↓reduceIte, Nat.reduceDiv, Nat.reduceMod]

/-- After j elements of what is left, from element i on, x being the sum before. -/
structure f64x_J (E : Env) (s : State) (i : Nat) (x : BitVec 64) (j : Nat) (u : State) : Prop where
  pc : u.pc = 0x86
  cnt : u.r 0 = BitVec.ofNat 64 (i + j)
  a : u.r 6 = s.r 6
  b : u.r 7 = s.r 7
  same : Same [0, 9] s u
  acc : lane 64 (u.v 0) 0 = rest E.add64 x (fun j => E.mul64 (elem64 s.mem (s.r 6) j) (elem64 s.mem (s.r 7) j)) i j

theorem f64x_left (E : Env) (s : State) (i : Nat) (x : BitVec 64) (q : Nat) (u : State) (hq : q < (s.r 8).toNat - i) (h : f64x_J E s i x q u) : ∃ t, Go (f64x E) u t ∧ f64x_J E s i x (q + 1) t := by
  have hn := (s.r 8).isLt
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hlt : (u.r 0).ult (u.r 8) = true := by
    rw [h2, h5.r 8 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hm := h5.mem
  have enter : ∃ t, Go (f64x E) u t ∧ t.pc = 0x8b ∧ t.r = u.r ∧ t.v = u.v ∧ t.mem = u.mem := by
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .at 0x86 h1 rfl (.at 0x89 (by simp [State.cmp, h1]) rfl ?_)
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, hlt, h1], rfl, rfl, rfl⟩
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := enter
  have body : ∃ t, Go (f64x E) t0 t ∧ f64x_J E s i x (q + 1) t := by
    rw [← r0] at h2 h3 h4
    have h5 : Same [0, 9] s t0 := ⟨m0.trans h5.mem, fun q hq => (congrFun r0 q).trans (h5.r q hq)⟩
    rw [← v0] at h6
    obtain ⟨pc, r, v, fl, m⟩ := t0
    cases p0
    simp only at h2 h3 h4 h6
    cases h5.mem
    refine ⟨?t1, ?g1, ?p1⟩
    case g1 =>
      iterate 5 refine .step rfl ?_
      exact .refl _
    refine ⟨rfl, ?_, ?_, ?_, h5.trans ⟨rfl, fun q hq => ?_⟩, ?_⟩
    · simp (disch := omega) only [State.keep, State.set, State.sse, State.vec, put_same, put_other, h2, ne_eq]; bv_omega
    · simp (disch := omega) only [State.keep, State.set, State.sse, State.vec, put_same, put_other, h3, ne_eq]
    · simp (disch := omega) only [State.keep, State.set, State.sse, State.vec, put_same, put_other, h4, ne_eq]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [State.set, State.keep, State.sse, State.vec, State.cmp, State.jump, put, hq]
    · simp (disch := omega) only [State.keep, State.set, ↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, ↓reduceIte, rest, h6, elem64]
      congr 3 <;> (first | bv_omega | (congr 1; bv_omega))
  obtain ⟨t, g, h⟩ := body
  exact ⟨t, g0.trans g, h⟩

/-- The loop of `dot` over f64 on x86-64, wherever it is run from: rsi and rdi hold where the elements of a and b begin, r8 how many there are. It comes to its end;
rax is `dot64` of them, whatever the operations on numbers with a point give; the memory is as it was, and all registers but rax, r9 and the vectors. -/
theorem dot_f64_x86 (E : Env) (s : State) (hp : s.pc = 0) :
    ∃ t, Go (f64x E) s t ∧ t.pc = 163 ∧ t.r 0 = dot64 E s.mem (s.r 6) (s.r 7) (s.r 8).toNat ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 9] → t.r q = s.r q := by
  obtain ⟨t0, g0, h0⟩ := f64x_first E s hp
  obtain ⟨t1, g1, h1⟩ := loop (f64x_I E s) _ (fun q u hq h => f64x_loop E s q u hq h) ((s.r 8).toNat / 8) (Nat.le_refl _) t0 h0
  obtain ⟨t2, g2, p2, r2, v2, m2⟩ := f64x_leave E s t1 h1
  obtain ⟨t3, g3, p3, r3, m3, h3⟩ := f64x_sum E t2 p2
  have e : ∀ k < 8, f64x_acc t2 k = lanes E.add64 0 (fun j => E.mul64 (elem64 s.mem (s.r 6) j) (elem64 s.mem (s.r 7) j)) 8 k ((s.r 8).toNat / 8) := fun k hk => by rw [← h1.acc k hk]; simp only [f64x_acc, v2]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega)] at h3
  have r3 := r3.trans r2
  obtain ⟨t4, g4, h4⟩ := loop (f64x_J E s (8 * ((s.r 8).toNat / 8)) _) _ (fun q u hq h => f64x_left E s _ _ q u hq h) ((s.r 8).toNat - 8 * ((s.r 8).toNat / 8)) (Nat.le_refl _) t3
    ⟨p3, by rw [r3, h1.cnt]; rfl, by rw [r3, h1.a], by rw [r3, h1.b], ⟨(m3.trans m2).trans h1.same.mem, fun q hq => (congrFun r3 q).trans (h1.same.r q hq)⟩, h3⟩
  have g := (((g0.trans g1).trans g2).trans g3).trans g4
  have hlt : (t4.r 0).ult (t4.r 8) = false := by
    have hn := (s.r 8).isLt
    rw [h4.cnt, h4.same.r 8 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have fin : ∃ t, Go (f64x E) t4 t ∧ t.pc = 163 ∧ t.r 0 = lane 64 (t4.v 0) 0 ∧ t.mem = t4.mem ∧ ∀ q, q ∉ [0, 9] → t.r q = t4.r q := by
    have h1 := h4.pc
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .at 0x86 h1 rfl (.at 0x89 (by simp [State.cmp, h1]) rfl ?_)
      refine .at 0x9e (by simp [State.cmp, State.jump, hlt]) rfl ?_
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, State.keep, hlt], ?_, rfl, fun q hq => ?_⟩
    · simp only [State.keep, State.cmp, State.jump, put_same]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [State.keep, State.cmp, State.jump, put, hq]
  obtain ⟨t5, g5, p5, x5, m5, r5⟩ := fin
  exact ⟨t5, g.trans g5, p5, by rw [x5, h4.acc]; rfl, m5.trans h4.same.mem, fun q hq => (r5 q hq).trans (h4.same.r q hq)⟩

end Ki.Vec
