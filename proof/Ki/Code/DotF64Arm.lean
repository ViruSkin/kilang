import Ki.Code.Lanes
/-! The loop of `dot` over f64, AArch64: the instructions, then what they come to (`dot_f64_arm`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def f64a (E : Env) : Code := [
  (0x0, "86f07d92", fun s => s.keep 4 6 (s.r 4 &&& 0xfffffffffffffff8)),  -- and x6, x4, #0xfffffffffffffff8
  (0x4, "00e4006f", fun s => s.vec 4 0 0),  -- movi v0.2d, #0000000000000000
  (0x8, "01e4006f", fun s => s.vec 4 1 0),  -- movi v1.2d, #0000000000000000
  (0xc, "02e4006f", fun s => s.vec 4 2 0),  -- movi v2.2d, #0000000000000000
  (0x10, "03e4006f", fun s => s.vec 4 3 0),  -- movi v3.2d, #0000000000000000
  (0x14, "050080d2", fun s => s.keep 4 5 0),  -- mov x5, #0
  (0x18, "bf0006eb", fun s => s.cmp 4 (s.r 5) (s.r 6)),  -- cmp x5, x6
  (0x1c, "e2010054", fun s => s.jump 4 88 fun a b => !a.ult b),  -- b.hs #60
  (0x20, "4414c1ac", fun s => ((s.vec 0 4 (mk 64 2 fun i => ld s.mem (s.r 2 + 0 + BitVec.ofNat 64 (8 * i)) 8)).vec 0 5 (mk 64 2 fun i => ld s.mem (s.r 2 + 16 + BitVec.ofNat 64 (8 * i)) 8)).keep 4 2 (s.r 2 + 32)),  -- ldp q4, q5, [x2], #32
  (0x24, "7044c1ac", fun s => ((s.vec 0 16 (mk 64 2 fun i => ld s.mem (s.r 3 + 0 + BitVec.ofNat 64 (8 * i)) 8)).vec 0 17 (mk 64 2 fun i => ld s.mem (s.r 3 + 16 + BitVec.ofNat 64 (8 * i)) 8)).keep 4 3 (s.r 3 + 32)),  -- ldp q16, q17, [x3], #32
  (0x28, "461cc1ac", fun s => ((s.vec 0 6 (mk 64 2 fun i => ld s.mem (s.r 2 + 0 + BitVec.ofNat 64 (8 * i)) 8)).vec 0 7 (mk 64 2 fun i => ld s.mem (s.r 2 + 16 + BitVec.ofNat 64 (8 * i)) 8)).keep 4 2 (s.r 2 + 32)),  -- ldp q6, q7, [x2], #32
  (0x2c, "724cc1ac", fun s => ((s.vec 0 18 (mk 64 2 fun i => ld s.mem (s.r 3 + 0 + BitVec.ofNat 64 (8 * i)) 8)).vec 0 19 (mk 64 2 fun i => ld s.mem (s.r 3 + 16 + BitVec.ofNat 64 (8 * i)) 8)).keep 4 3 (s.r 3 + 32)),  -- ldp q18, q19, [x3], #32
  (0x30, "84dc706e", fun s => s.vec 4 4 (mk 64 2 fun i => E.mul64 (lane 64 (s.v 4) i) (lane 64 (s.v 16) i))),  -- fmul v4.2d, v4.2d, v16.2d
  (0x34, "a5dc716e", fun s => s.vec 4 5 (mk 64 2 fun i => E.mul64 (lane 64 (s.v 5) i) (lane 64 (s.v 17) i))),  -- fmul v5.2d, v5.2d, v17.2d
  (0x38, "c6dc726e", fun s => s.vec 4 6 (mk 64 2 fun i => E.mul64 (lane 64 (s.v 6) i) (lane 64 (s.v 18) i))),  -- fmul v6.2d, v6.2d, v18.2d
  (0x3c, "e7dc736e", fun s => s.vec 4 7 (mk 64 2 fun i => E.mul64 (lane 64 (s.v 7) i) (lane 64 (s.v 19) i))),  -- fmul v7.2d, v7.2d, v19.2d
  (0x40, "00d4644e", fun s => s.vec 4 0 (mk 64 2 fun i => E.add64 (lane 64 (s.v 0) i) (lane 64 (s.v 4) i))),  -- fadd v0.2d, v0.2d, v4.2d
  (0x44, "21d4654e", fun s => s.vec 4 1 (mk 64 2 fun i => E.add64 (lane 64 (s.v 1) i) (lane 64 (s.v 5) i))),  -- fadd v1.2d, v1.2d, v5.2d
  (0x48, "42d4664e", fun s => s.vec 4 2 (mk 64 2 fun i => E.add64 (lane 64 (s.v 2) i) (lane 64 (s.v 6) i))),  -- fadd v2.2d, v2.2d, v6.2d
  (0x4c, "63d4674e", fun s => s.vec 4 3 (mk 64 2 fun i => E.add64 (lane 64 (s.v 3) i) (lane 64 (s.v 7) i))),  -- fadd v3.2d, v3.2d, v7.2d
  (0x50, "a5200091", fun s => s.keep 4 5 (s.r 5 + 8)),  -- add x5, x5, #8
  (0x54, "f1ffff17", fun s => { s with pc := 24 }),  -- b #-60
  (0x58, "00d4624e", fun s => s.vec 4 0 (mk 64 2 fun i => E.add64 (lane 64 (s.v 0) i) (lane 64 (s.v 2) i))),  -- fadd v0.2d, v0.2d, v2.2d
  (0x5c, "21d4634e", fun s => s.vec 4 1 (mk 64 2 fun i => E.add64 (lane 64 (s.v 1) i) (lane 64 (s.v 3) i))),  -- fadd v1.2d, v1.2d, v3.2d
  (0x60, "00d4614e", fun s => s.vec 4 0 (mk 64 2 fun i => E.add64 (lane 64 (s.v 0) i) (lane 64 (s.v 1) i))),  -- fadd v0.2d, v0.2d, v1.2d
  (0x64, "00d8707e", fun s => s.vec 4 0 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 0) 0) (lane 64 (s.v 0) 1))),  -- faddp d0, v0.2d
  (0x68, "bf0004eb", fun s => s.cmp 4 (s.r 5) (s.r 4)),  -- cmp x5, x4
  (0x6c, "e2000054", fun s => s.jump 4 136 fun a b => !a.ult b),  -- b.hs #28
  (0x70, "448440fc", fun s => (s.vec 0 4 (mk 64 1 fun _ => ld s.mem (s.r 2) 8)).keep 4 2 (s.r 2 + 8)),  -- ldr d4, [x2], #8
  (0x74, "658440fc", fun s => (s.vec 0 5 (mk 64 1 fun _ => ld s.mem (s.r 3) 8)).keep 4 3 (s.r 3 + 8)),  -- ldr d5, [x3], #8
  (0x78, "8408651e", fun s => s.vec 4 4 (mk 64 1 fun _ => E.mul64 (lane 64 (s.v 4) 0) (lane 64 (s.v 5) 0))),  -- fmul d4, d4, d5
  (0x7c, "0028641e", fun s => s.vec 4 0 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 0) 0) (lane 64 (s.v 4) 0))),  -- fadd d0, d0, d4
  (0x80, "a5040091", fun s => s.keep 4 5 (s.r 5 + 1)),  -- add x5, x5, #1
  (0x84, "f9ffff17", fun s => { s with pc := 104 }),  -- b #-28
  (0x88, "0000669e", fun s => s.keep 4 0 (lane 64 (s.v 0) 0))]  -- fmov x0, d0

theorem f64a_bytes (E : Env) : (f64a E).fits 0 140 = true ∧ ((Ki.Code.ops.find? (·.name = "arm dot-f64")).map (·.code)) = some (f64a E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "arm dot-f64")).map (·.code)) = some (f64a ⟨fun _ _ _ => 0, fun a _ => a, fun a _ => a, fun a _ => a, fun a _ => a⟩).bytes)

/-- Where lane k of the sum is kept. -/
def f64a_acc (s : State) (k : Nat) : BitVec 64 := lane 64 (s.v (k / 2)) (k % 2)

theorem f64a_b0 (E : Env) (s : State) (a b : W) (q : Nat) (hi : s.r 2 = a + BitVec.ofNat 64 (8 * (8 * q)) ∧ s.r 3 = b + BitVec.ofNat 64 (8 * (8 * q))) (hp : s.pc = 0x20) :
    ∃ t, Go (f64a E) s t ∧ t.pc = 0x30 ∧ t.r 2 = s.r 2 + 64 ∧ t.r 3 = s.r 3 + 64 ∧ Same [2, 3] s t ∧ (∀ d < 4, t.v d = s.v d) ∧
    ∀ d < 4, ∀ k < 2, lane 64 (t.v (4 + d)) k = elem64 s.mem a (8 * q + (2 * d + k)) ∧ lane 64 (t.v (16 + d)) k = elem64 s.mem b (8 * q + (2 * d + k)) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  obtain ⟨h2, h3⟩ := hi
  simp only at h2 h3
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, ?_, ?_, ⟨rfl, fun q hq => ?_⟩, fun d hd => ?_, fun d hd k hk => ?_⟩
  · simp (disch := omega) only [State.vec, State.keep, put_same, put_other, lane_mk, ne_eq, BitVec.add_assoc]; rfl
  · simp (disch := omega) only [State.vec, State.keep, put_same, put_other, lane_mk, ne_eq, BitVec.add_assoc]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.keep, State.vec, put, hq]
  · simp (disch := omega) only [State.vec, State.keep, put_same, put_other, lane_mk, ne_eq]
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> constructor <;> simp (disch := omega) only [State.vec, State.keep, put_same, put_other, lane_mk, ne_eq, Nat.reduceAdd, h2, h3, elem64] <;> congr 1 <;> bv_omega

theorem f64a_b1 (E : Env) (s : State) (hp : s.pc = 0x30) :
    ∃ t, Go (f64a E) s t ∧ t.pc = 0x40 ∧ t.r = s.r ∧ t.mem = s.mem ∧ (∀ d < 4, t.v d = s.v d) ∧
    ∀ d < 4, ∀ k < 2, lane 64 (t.v (4 + d)) k = E.mul64 (lane 64 (s.v (4 + d)) k) (lane 64 (s.v (16 + d)) k) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun d hd => ?_, fun d hd k hk => ?_⟩
  · simp (disch := omega) only [State.vec, State.keep, put_same, put_other, lane_mk, ne_eq]
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp (disch := omega) only [State.vec, State.keep, put_same, put_other, lane_mk, ne_eq, Nat.reduceAdd]

theorem f64a_b2 (E : Env) (s : State) (hp : s.pc = 0x40) :
    ∃ t, Go (f64a E) s t ∧ t.pc = 0x18 ∧ t.r 5 = s.r 5 + 8 ∧ Same [5] s t ∧
    ∀ d < 4, ∀ k < 2, lane 64 (t.v d) k = E.add64 (lane 64 (s.v d) k) (lane 64 (s.v (4 + d)) k) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, ⟨rfl, fun q hq => ?_⟩, fun d hd k hk => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.keep, State.vec, put, hq]
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp (disch := omega) only [State.vec, State.keep, put_same, put_other, lane_mk, ne_eq, Nat.reduceAdd]

/-- After q rounds of the first loop, begun from s. -/
structure f64a_I (E : Env) (s : State) (q : Nat) (u : State) : Prop where
  pc : u.pc = 0x18
  cnt : u.r 5 = BitVec.ofNat 64 (8 * q)
  lim : u.r 6 = BitVec.ofNat 64 (8 * ((s.r 4).toNat / 8))
  a : u.r 2 = s.r 2 + BitVec.ofNat 64 (8 * (8 * q))
  b : u.r 3 = s.r 3 + BitVec.ofNat 64 (8 * (8 * q))
  same : Same [0, 2, 3, 5, 6] s u
  acc : ∀ k < 8, f64a_acc u k = lanes E.add64 0 (fun j => E.mul64 (elem64 s.mem (s.r 2) j) (elem64 s.mem (s.r 3) j)) 8 k q

theorem f64a_first (E : Env) (s : State) (hp : s.pc = 0) : ∃ t, Go (f64a E) s t ∧ f64a_I E s 0 t := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 6 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, ?_, ?_, ?_, ⟨rfl, fun q hq => ?_⟩, fun k hk => ?_⟩
  · show r 4 &&& _ = _
    rw [mask (r 4) _ 3 (by decide)]
    congr 1
    dsimp only
    omega
  · show r 2 = r 2 + 0#64; simp
  · show r 3 = r 3 + 0#64; simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.sse, State.vec, State.cmp, State.jump, put, hq]
  · have : k / 2 = 0 ∨ k / 2 = 1 ∨ k / 2 = 2 ∨ k / 2 = 3 := by omega
    unfold f64a_acc
    rcases this with e | e | e | e <;> rw [e] <;> simp (disch := omega) only [State.vec, put_same, put_other, lane_zero, lanes, State.keep, ne_eq]

theorem f64a_loop (E : Env) (s : State) (q : Nat) (u : State) (hq : q < (s.r 4).toNat / 8) (h : f64a_I E s q u) : ∃ t, Go (f64a E) u t ∧ f64a_I E s (q + 1) t := by
  have hn := (s.r 4).isLt
  have enter : ∃ t, Go (f64a E) u t ∧ t.pc = 0x20 ∧ t.r = u.r ∧ t.v = u.v ∧ t.mem = u.mem := by
    have hlt : (u.r 5).ult (u.r 6) = true := by rw [h.cnt, h.lim, ult_ofNat (by omega) (by omega)]; simp; omega
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .at 0x18 h.pc rfl (.at 0x1c (by simp [State.cmp, h.pc]) rfl ?_)
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, hlt, h.pc], rfl, rfl, rfl⟩
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := enter
  obtain ⟨t1, g1, p1, x1, y1, k1, v1, e1⟩ := f64a_b0 E t0 (s.r 2) (s.r 3) q (by rw [r0]; exact ⟨h.a, h.b⟩) p0
  obtain ⟨t2, g2, p2, r2, m2, v2, e2⟩ := f64a_b1 E t1 p1
  obtain ⟨t3, g3, p3, x3, k3, e3⟩ := f64a_b2 E t2 p2
  refine ⟨t3, ((g0.trans g1).trans g2).trans g3, p3, ?_, ?_, ?_, ?_, h.same.trans ⟨((k3.mem.trans m2).trans k1.mem).trans m0, fun q hq => ?_⟩, fun k hk => ?_⟩
  · rw [x3, r2, k1.r 5 (by decide), r0, h.cnt]; bv_omega
  · rw [k3.r 6 (by decide), r2, k1.r 6 (by decide), r0, h.lim]
  · rw [k3.r 2 (by decide), r2, x1, r0, h.a, BitVec.add_assoc]; congr 1; bv_omega
  · rw [k3.r 3 (by decide), r2, y1, r0, h.b, BitVec.add_assoc]; congr 1; bv_omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [k3.r q (by simp [hq]), r2, k1.r q (by simp [hq]), r0]
  · have hk' := h.acc k hk
    simp only [f64a_acc, lanes] at hk' ⊢
    have h1 : k / 2 < 4 := by omega
    have h2 : k % 2 < 2 := by omega
    have h3 : 2 * (k / 2) + k % 2 = k := by omega
    rw [← hk', ← v0, e3 _ h1 _ h2, e2 _ h1 _ h2, v2 _ h1, v1 _ h1, (e1 _ h1 _ h2).1, (e1 _ h1 _ h2).2, h3, m0, h.same.mem]

theorem f64a_leave (E : Env) (s u : State) (h : f64a_I E s ((s.r 4).toNat / 8) u) : ∃ t, Go (f64a E) u t ∧ t.pc = 0x58 ∧ t.r = u.r ∧ t.v = u.v ∧ t.mem = u.mem := by
  have hlt : (u.r 5).ult (u.r 6) = false := by rw [h.cnt, h.lim]; simp [BitVec.ult]
  refine ⟨?t0, ?g0, ?p0⟩
  case g0 =>
    refine .at 0x18 h.pc rfl (.at 0x1c (by simp [State.cmp, h.pc]) rfl ?_)
    exact .refl _
  refine ⟨by simp [State.cmp, State.jump, hlt, h.pc], rfl, rfl, rfl⟩

theorem f64a_sum (E : Env) (s : State) (hp : s.pc = 0x58) : ∃ t, Go (f64a E) s t ∧ t.pc = 0x68 ∧ t.r = s.r ∧ t.mem = s.mem ∧
    lane 64 (t.v 0) 0 = E.add64 (E.add64 (E.add64 (f64a_acc s 0) (f64a_acc s 4)) (E.add64 (f64a_acc s 2) (f64a_acc s 6))) (E.add64 (E.add64 (f64a_acc s 1) (f64a_acc s 5)) (E.add64 (f64a_acc s 3) (f64a_acc s 7))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, f64a_acc, ne_eq, ↓reduceIte, Nat.reduceDiv, Nat.reduceMod]

/-- After j elements of what is left, from element i on, x being the sum before. -/
structure f64a_J (E : Env) (s : State) (i : Nat) (x : BitVec 64) (j : Nat) (u : State) : Prop where
  pc : u.pc = 0x68
  cnt : u.r 5 = BitVec.ofNat 64 (i + j)
  a : u.r 2 = s.r 2 + BitVec.ofNat 64 (8 * (i + j))
  b : u.r 3 = s.r 3 + BitVec.ofNat 64 (8 * (i + j))
  same : Same [0, 2, 3, 5, 6] s u
  acc : lane 64 (u.v 0) 0 = rest E.add64 x (fun j => E.mul64 (elem64 s.mem (s.r 2) j) (elem64 s.mem (s.r 3) j)) i j

theorem f64a_left (E : Env) (s : State) (i : Nat) (x : BitVec 64) (q : Nat) (u : State) (hq : q < (s.r 4).toNat - i) (h : f64a_J E s i x q u) : ∃ t, Go (f64a E) u t ∧ f64a_J E s i x (q + 1) t := by
  have hn := (s.r 4).isLt
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hlt : (u.r 5).ult (u.r 4) = true := by
    rw [h2, h5.r 4 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hm := h5.mem
  have enter : ∃ t, Go (f64a E) u t ∧ t.pc = 0x70 ∧ t.r = u.r ∧ t.v = u.v ∧ t.mem = u.mem := by
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .at 0x68 h1 rfl (.at 0x6c (by simp [State.cmp, h1]) rfl ?_)
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, hlt, h1], rfl, rfl, rfl⟩
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := enter
  have body : ∃ t, Go (f64a E) t0 t ∧ f64a_J E s i x (q + 1) t := by
    rw [← r0] at h2 h3 h4
    have h5 : Same [0, 2, 3, 5, 6] s t0 := ⟨m0.trans h5.mem, fun q hq => (congrFun r0 q).trans (h5.r q hq)⟩
    rw [← v0] at h6
    obtain ⟨pc, r, v, fl, m⟩ := t0
    cases p0
    simp only at h2 h3 h4 h6
    cases h5.mem
    refine ⟨?t1, ?g1, ?p1⟩
    case g1 =>
      iterate 6 refine .step rfl ?_
      exact .refl _
    refine ⟨rfl, ?_, ?_, ?_, h5.trans ⟨rfl, fun q hq => ?_⟩, ?_⟩
    · simp (disch := omega) only [State.keep, State.set, State.sse, State.vec, put_same, put_other, h2, ne_eq]; bv_omega
    · simp (disch := omega) only [State.keep, State.set, State.sse, State.vec, put_same, put_other, h3, ne_eq]; rw [BitVec.add_assoc]; congr 1; bv_omega
    · simp (disch := omega) only [State.keep, State.set, State.sse, State.vec, put_same, put_other, h4, ne_eq]; rw [BitVec.add_assoc]; congr 1; bv_omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [State.set, State.keep, State.sse, State.vec, State.cmp, State.jump, put, hq]
    · simp (disch := omega) only [State.keep, State.set, ↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, ↓reduceIte, rest, h6, elem64]
      simp only [h3, h4]
  obtain ⟨t, g, h⟩ := body
  exact ⟨t, g0.trans g, h⟩

/-- The loop of `dot` over f64 on AArch64, wherever it is run from: x2 and x3 hold where the elements of a and b begin, x4 how many there are. It comes to its end;
x0 is `dot64` of them, whatever the operations on numbers with a point give; the memory is as it was, and all registers but x0, x2, x3, x5, x6 and the vectors. -/
theorem dot_f64_arm (E : Env) (s : State) (hp : s.pc = 0) :
    ∃ t, Go (f64a E) s t ∧ t.pc = 140 ∧ t.r 0 = dot64 E s.mem (s.r 2) (s.r 3) (s.r 4).toNat ∧ t.mem = s.mem ∧ ∀ q, q ∉ [0, 2, 3, 5, 6] → t.r q = s.r q := by
  obtain ⟨t0, g0, h0⟩ := f64a_first E s hp
  obtain ⟨t1, g1, h1⟩ := loop (f64a_I E s) _ (fun q u hq h => f64a_loop E s q u hq h) ((s.r 4).toNat / 8) (Nat.le_refl _) t0 h0
  obtain ⟨t2, g2, p2, r2, v2, m2⟩ := f64a_leave E s t1 h1
  obtain ⟨t3, g3, p3, r3, m3, h3⟩ := f64a_sum E t2 p2
  have e : ∀ k < 8, f64a_acc t2 k = lanes E.add64 0 (fun j => E.mul64 (elem64 s.mem (s.r 2) j) (elem64 s.mem (s.r 3) j)) 8 k ((s.r 4).toNat / 8) := fun k hk => by rw [← h1.acc k hk]; simp only [f64a_acc, v2]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega)] at h3
  have r3 := r3.trans r2
  obtain ⟨t4, g4, h4⟩ := loop (f64a_J E s (8 * ((s.r 4).toNat / 8)) _) _ (fun q u hq h => f64a_left E s _ _ q u hq h) ((s.r 4).toNat - 8 * ((s.r 4).toNat / 8)) (Nat.le_refl _) t3
    ⟨p3, by rw [r3, h1.cnt]; rfl, by rw [r3, h1.a]; rfl, by rw [r3, h1.b]; rfl, ⟨(m3.trans m2).trans h1.same.mem, fun q hq => (congrFun r3 q).trans (h1.same.r q hq)⟩, h3⟩
  have g := (((g0.trans g1).trans g2).trans g3).trans g4
  have hlt : (t4.r 5).ult (t4.r 4) = false := by
    have hn := (s.r 4).isLt
    rw [h4.cnt, h4.same.r 4 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have fin : ∃ t, Go (f64a E) t4 t ∧ t.pc = 140 ∧ t.r 0 = lane 64 (t4.v 0) 0 ∧ t.mem = t4.mem ∧ ∀ q, q ∉ [0, 2, 3, 5, 6] → t.r q = t4.r q := by
    have h1 := h4.pc
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .at 0x68 h1 rfl (.at 0x6c (by simp [State.cmp, h1]) rfl ?_)
      refine .at 0x88 (by simp [State.cmp, State.jump, hlt]) rfl ?_
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, State.keep, hlt], ?_, rfl, fun q hq => ?_⟩
    · simp only [State.keep, State.cmp, State.jump, put_same]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [State.keep, State.cmp, State.jump, put, hq]
  obtain ⟨t5, g5, p5, x5, m5, r5⟩ := fin
  exact ⟨t5, g.trans g5, p5, by rw [x5, h4.acc]; rfl, m5.trans h4.same.mem, fun q hq => (r5 q hq).trans (h4.same.r q hq)⟩

end Ki.Vec
