import Ki.Code.Lanes
/-! The loop of `dot` over f64, RISC-V: the instructions, then what they come to (`dot_f64_rv`). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

def f64r (E : Env) : Code := [
  (0x0, "137887ff", fun s => s.keep 4 16 (s.r 14 &&& 0xfffffffffffffff8)),  -- andi a6, a4, -8
  (0x4, "530000f2", fun s => s.vec 4 0 0),  -- fmv.d.x ft0, zero
  (0x8, "d30000f2", fun s => s.vec 4 1 0),  -- fmv.d.x ft1, zero
  (0xc, "530100f2", fun s => s.vec 4 2 0),  -- fmv.d.x ft2, zero
  (0x10, "d30100f2", fun s => s.vec 4 3 0),  -- fmv.d.x ft3, zero
  (0x14, "530200f2", fun s => s.vec 4 4 0),  -- fmv.d.x ft4, zero
  (0x18, "d30200f2", fun s => s.vec 4 5 0),  -- fmv.d.x ft5, zero
  (0x1c, "530300f2", fun s => s.vec 4 6 0),  -- fmv.d.x ft6, zero
  (0x20, "d30300f2", fun s => s.vec 4 7 0),  -- fmv.d.x ft7, zero
  (0x24, "93070000", fun s => s.keep 4 15 0),  -- li a5, 0
  (0x28, "63fa0709", fun s => (s.cmp 0 (s.r 15) (s.r 16)).jump 4 188 fun a b => !a.ult b),  -- bgeu a5, a6, 148
  (0x2c, "073e0600", fun s => s.vec 4 28 (mk 64 1 fun _ => ld s.mem (s.r 12) 8)),  -- fld ft8, 0(a2)
  (0x30, "87be0600", fun s => s.vec 4 29 (mk 64 1 fun _ => ld s.mem (s.r 13) 8)),  -- fld ft9, 0(a3)
  (0x34, "537ede13", fun s => s.vec 4 28 (mk 64 1 fun _ => E.mul64 (lane 64 (s.v 28) 0) (lane 64 (s.v 29) 0))),  -- fmul.d ft8, ft8, ft9
  (0x38, "5370c003", fun s => s.vec 4 0 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 0) 0) (lane 64 (s.v 28) 0))),  -- fadd.d ft0, ft0, ft8
  (0x3c, "073e8600", fun s => s.vec 4 28 (mk 64 1 fun _ => ld s.mem (s.r 12 + 8) 8)),  -- fld ft8, 8(a2)
  (0x40, "87be8600", fun s => s.vec 4 29 (mk 64 1 fun _ => ld s.mem (s.r 13 + 8) 8)),  -- fld ft9, 8(a3)
  (0x44, "537ede13", fun s => s.vec 4 28 (mk 64 1 fun _ => E.mul64 (lane 64 (s.v 28) 0) (lane 64 (s.v 29) 0))),  -- fmul.d ft8, ft8, ft9
  (0x48, "d3f0c003", fun s => s.vec 4 1 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 1) 0) (lane 64 (s.v 28) 0))),  -- fadd.d ft1, ft1, ft8
  (0x4c, "073e0601", fun s => s.vec 4 28 (mk 64 1 fun _ => ld s.mem (s.r 12 + 16) 8)),  -- fld ft8, 16(a2)
  (0x50, "87be0601", fun s => s.vec 4 29 (mk 64 1 fun _ => ld s.mem (s.r 13 + 16) 8)),  -- fld ft9, 16(a3)
  (0x54, "537ede13", fun s => s.vec 4 28 (mk 64 1 fun _ => E.mul64 (lane 64 (s.v 28) 0) (lane 64 (s.v 29) 0))),  -- fmul.d ft8, ft8, ft9
  (0x58, "5371c103", fun s => s.vec 4 2 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 2) 0) (lane 64 (s.v 28) 0))),  -- fadd.d ft2, ft2, ft8
  (0x5c, "073e8601", fun s => s.vec 4 28 (mk 64 1 fun _ => ld s.mem (s.r 12 + 24) 8)),  -- fld ft8, 24(a2)
  (0x60, "87be8601", fun s => s.vec 4 29 (mk 64 1 fun _ => ld s.mem (s.r 13 + 24) 8)),  -- fld ft9, 24(a3)
  (0x64, "537ede13", fun s => s.vec 4 28 (mk 64 1 fun _ => E.mul64 (lane 64 (s.v 28) 0) (lane 64 (s.v 29) 0))),  -- fmul.d ft8, ft8, ft9
  (0x68, "d3f1c103", fun s => s.vec 4 3 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 3) 0) (lane 64 (s.v 28) 0))),  -- fadd.d ft3, ft3, ft8
  (0x6c, "073e0602", fun s => s.vec 4 28 (mk 64 1 fun _ => ld s.mem (s.r 12 + 32) 8)),  -- fld ft8, 32(a2)
  (0x70, "87be0602", fun s => s.vec 4 29 (mk 64 1 fun _ => ld s.mem (s.r 13 + 32) 8)),  -- fld ft9, 32(a3)
  (0x74, "537ede13", fun s => s.vec 4 28 (mk 64 1 fun _ => E.mul64 (lane 64 (s.v 28) 0) (lane 64 (s.v 29) 0))),  -- fmul.d ft8, ft8, ft9
  (0x78, "5372c203", fun s => s.vec 4 4 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 4) 0) (lane 64 (s.v 28) 0))),  -- fadd.d ft4, ft4, ft8
  (0x7c, "073e8602", fun s => s.vec 4 28 (mk 64 1 fun _ => ld s.mem (s.r 12 + 40) 8)),  -- fld ft8, 40(a2)
  (0x80, "87be8602", fun s => s.vec 4 29 (mk 64 1 fun _ => ld s.mem (s.r 13 + 40) 8)),  -- fld ft9, 40(a3)
  (0x84, "537ede13", fun s => s.vec 4 28 (mk 64 1 fun _ => E.mul64 (lane 64 (s.v 28) 0) (lane 64 (s.v 29) 0))),  -- fmul.d ft8, ft8, ft9
  (0x88, "d3f2c203", fun s => s.vec 4 5 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 5) 0) (lane 64 (s.v 28) 0))),  -- fadd.d ft5, ft5, ft8
  (0x8c, "073e0603", fun s => s.vec 4 28 (mk 64 1 fun _ => ld s.mem (s.r 12 + 48) 8)),  -- fld ft8, 48(a2)
  (0x90, "87be0603", fun s => s.vec 4 29 (mk 64 1 fun _ => ld s.mem (s.r 13 + 48) 8)),  -- fld ft9, 48(a3)
  (0x94, "537ede13", fun s => s.vec 4 28 (mk 64 1 fun _ => E.mul64 (lane 64 (s.v 28) 0) (lane 64 (s.v 29) 0))),  -- fmul.d ft8, ft8, ft9
  (0x98, "5373c303", fun s => s.vec 4 6 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 6) 0) (lane 64 (s.v 28) 0))),  -- fadd.d ft6, ft6, ft8
  (0x9c, "073e8603", fun s => s.vec 4 28 (mk 64 1 fun _ => ld s.mem (s.r 12 + 56) 8)),  -- fld ft8, 56(a2)
  (0xa0, "87be8603", fun s => s.vec 4 29 (mk 64 1 fun _ => ld s.mem (s.r 13 + 56) 8)),  -- fld ft9, 56(a3)
  (0xa4, "537ede13", fun s => s.vec 4 28 (mk 64 1 fun _ => E.mul64 (lane 64 (s.v 28) 0) (lane 64 (s.v 29) 0))),  -- fmul.d ft8, ft8, ft9
  (0xa8, "d3f3c303", fun s => s.vec 4 7 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 7) 0) (lane 64 (s.v 28) 0))),  -- fadd.d ft7, ft7, ft8
  (0xac, "13060604", fun s => s.keep 4 12 (s.r 12 + 64)),  -- addi a2, a2, 64
  (0xb0, "93860604", fun s => s.keep 4 13 (s.r 13 + 64)),  -- addi a3, a3, 64
  (0xb4, "93878700", fun s => s.keep 4 15 (s.r 15 + 8)),  -- addi a5, a5, 8
  (0xb8, "6ff01ff7", fun s => { s with pc := 40 }),  -- j -144
  (0xbc, "53704002", fun s => s.vec 4 0 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 0) 0) (lane 64 (s.v 4) 0))),  -- fadd.d ft0, ft0, ft4
  (0xc0, "d3f05002", fun s => s.vec 4 1 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 1) 0) (lane 64 (s.v 5) 0))),  -- fadd.d ft1, ft1, ft5
  (0xc4, "53716102", fun s => s.vec 4 2 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 2) 0) (lane 64 (s.v 6) 0))),  -- fadd.d ft2, ft2, ft6
  (0xc8, "d3f17102", fun s => s.vec 4 3 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 3) 0) (lane 64 (s.v 7) 0))),  -- fadd.d ft3, ft3, ft7
  (0xcc, "53702002", fun s => s.vec 4 0 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 0) 0) (lane 64 (s.v 2) 0))),  -- fadd.d ft0, ft0, ft2
  (0xd0, "d3f03002", fun s => s.vec 4 1 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 1) 0) (lane 64 (s.v 3) 0))),  -- fadd.d ft1, ft1, ft3
  (0xd4, "53701002", fun s => s.vec 4 0 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 0) 0) (lane 64 (s.v 1) 0))),  -- fadd.d ft0, ft0, ft1
  (0xd8, "63f2e702", fun s => (s.cmp 0 (s.r 15) (s.r 14)).jump 4 252 fun a b => !a.ult b),  -- bgeu a5, a4, 36
  (0xdc, "073e0600", fun s => s.vec 4 28 (mk 64 1 fun _ => ld s.mem (s.r 12) 8)),  -- fld ft8, 0(a2)
  (0xe0, "87be0600", fun s => s.vec 4 29 (mk 64 1 fun _ => ld s.mem (s.r 13) 8)),  -- fld ft9, 0(a3)
  (0xe4, "537ede13", fun s => s.vec 4 28 (mk 64 1 fun _ => E.mul64 (lane 64 (s.v 28) 0) (lane 64 (s.v 29) 0))),  -- fmul.d ft8, ft8, ft9
  (0xe8, "5370c003", fun s => s.vec 4 0 (mk 64 1 fun _ => E.add64 (lane 64 (s.v 0) 0) (lane 64 (s.v 28) 0))),  -- fadd.d ft0, ft0, ft8
  (0xec, "13068600", fun s => s.keep 4 12 (s.r 12 + 8)),  -- addi a2, a2, 8
  (0xf0, "93868600", fun s => s.keep 4 13 (s.r 13 + 8)),  -- addi a3, a3, 8
  (0xf4, "93871700", fun s => s.keep 4 15 (s.r 15 + 1)),  -- addi a5, a5, 1
  (0xf8, "6ff01ffe", fun s => { s with pc := 216 }),  -- j -32
  (0xfc, "530500e2", fun s => s.keep 4 10 (lane 64 (s.v 0) 0))]  -- fmv.x.d a0, ft0

theorem f64r_bytes (E : Env) : (f64r E).fits 0 256 = true ∧ ((Ki.Code.ops.find? (·.name = "rv dot-f64")).map (·.code)) = some (f64r E).bytes := by
  constructor
  · rfl
  · exact (by decide +kernel : ((Ki.Code.ops.find? (·.name = "rv dot-f64")).map (·.code)) = some (f64r ⟨fun _ _ _ => 0, fun a _ => a, fun a _ => a, fun a _ => a, fun a _ => a⟩).bytes)

/-- Where lane k of the sum is kept. -/
def f64r_acc (s : State) (k : Nat) : BitVec 64 := lane 64 (s.v k) 0

theorem f64r_b0 (E : Env) (s : State) (a b : W) (q : Nat) (hi : s.r 12 = a + BitVec.ofNat 64 (8 * (8 * q)) ∧ s.r 13 = b + BitVec.ofNat 64 (8 * (8 * q))) (hp : s.pc = 0x2c) : ∃ t, Go (f64r E) s t ∧ t.pc = 0x3c ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 1, lane 64 (t.v 0) 0 = E.add64 (lane 64 (s.v 0) 0) (E.mul64 (elem64 s.mem a (8 * q + 0)) (elem64 s.mem b (8 * q + 0)))) ∧ ∀ q < 8, q ≠ 0 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

theorem f64r_b1 (E : Env) (s : State) (a b : W) (q : Nat) (hi : s.r 12 = a + BitVec.ofNat 64 (8 * (8 * q)) ∧ s.r 13 = b + BitVec.ofNat 64 (8 * (8 * q))) (hp : s.pc = 0x3c) : ∃ t, Go (f64r E) s t ∧ t.pc = 0x4c ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 1, lane 64 (t.v 1) 0 = E.add64 (lane 64 (s.v 1) 0) (E.mul64 (elem64 s.mem a (8 * q + 1)) (elem64 s.mem b (8 * q + 1)))) ∧ ∀ q < 8, q ≠ 1 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

theorem f64r_b2 (E : Env) (s : State) (a b : W) (q : Nat) (hi : s.r 12 = a + BitVec.ofNat 64 (8 * (8 * q)) ∧ s.r 13 = b + BitVec.ofNat 64 (8 * (8 * q))) (hp : s.pc = 0x4c) : ∃ t, Go (f64r E) s t ∧ t.pc = 0x5c ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 1, lane 64 (t.v 2) 0 = E.add64 (lane 64 (s.v 2) 0) (E.mul64 (elem64 s.mem a (8 * q + 2)) (elem64 s.mem b (8 * q + 2)))) ∧ ∀ q < 8, q ≠ 2 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

theorem f64r_b3 (E : Env) (s : State) (a b : W) (q : Nat) (hi : s.r 12 = a + BitVec.ofNat 64 (8 * (8 * q)) ∧ s.r 13 = b + BitVec.ofNat 64 (8 * (8 * q))) (hp : s.pc = 0x5c) : ∃ t, Go (f64r E) s t ∧ t.pc = 0x6c ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 1, lane 64 (t.v 3) 0 = E.add64 (lane 64 (s.v 3) 0) (E.mul64 (elem64 s.mem a (8 * q + 3)) (elem64 s.mem b (8 * q + 3)))) ∧ ∀ q < 8, q ≠ 3 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

theorem f64r_b4 (E : Env) (s : State) (a b : W) (q : Nat) (hi : s.r 12 = a + BitVec.ofNat 64 (8 * (8 * q)) ∧ s.r 13 = b + BitVec.ofNat 64 (8 * (8 * q))) (hp : s.pc = 0x6c) : ∃ t, Go (f64r E) s t ∧ t.pc = 0x7c ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 1, lane 64 (t.v 4) 0 = E.add64 (lane 64 (s.v 4) 0) (E.mul64 (elem64 s.mem a (8 * q + 4)) (elem64 s.mem b (8 * q + 4)))) ∧ ∀ q < 8, q ≠ 4 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

theorem f64r_b5 (E : Env) (s : State) (a b : W) (q : Nat) (hi : s.r 12 = a + BitVec.ofNat 64 (8 * (8 * q)) ∧ s.r 13 = b + BitVec.ofNat 64 (8 * (8 * q))) (hp : s.pc = 0x7c) : ∃ t, Go (f64r E) s t ∧ t.pc = 0x8c ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 1, lane 64 (t.v 5) 0 = E.add64 (lane 64 (s.v 5) 0) (E.mul64 (elem64 s.mem a (8 * q + 5)) (elem64 s.mem b (8 * q + 5)))) ∧ ∀ q < 8, q ≠ 5 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

theorem f64r_b6 (E : Env) (s : State) (a b : W) (q : Nat) (hi : s.r 12 = a + BitVec.ofNat 64 (8 * (8 * q)) ∧ s.r 13 = b + BitVec.ofNat 64 (8 * (8 * q))) (hp : s.pc = 0x8c) : ∃ t, Go (f64r E) s t ∧ t.pc = 0x9c ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 1, lane 64 (t.v 6) 0 = E.add64 (lane 64 (s.v 6) 0) (E.mul64 (elem64 s.mem a (8 * q + 6)) (elem64 s.mem b (8 * q + 6)))) ∧ ∀ q < 8, q ≠ 6 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

theorem f64r_b7 (E : Env) (s : State) (a b : W) (q : Nat) (hi : s.r 12 = a + BitVec.ofNat 64 (8 * (8 * q)) ∧ s.r 13 = b + BitVec.ofNat 64 (8 * (8 * q))) (hp : s.pc = 0x9c) : ∃ t, Go (f64r E) s t ∧ t.pc = 0xac ∧ t.r = s.r ∧ t.mem = s.mem ∧
    (∀ k < 1, lane 64 (t.v 7) 0 = E.add64 (lane 64 (s.v 7) 0) (E.mul64 (elem64 s.mem a (8 * q + 7)) (elem64 s.mem b (8 * q + 7)))) ∧ ∀ q < 8, q ≠ 7 → t.v q = s.v q := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  try simp only at hi
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 4 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, fun k hk => ?_, fun q h1 h2 => ?_⟩
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, ne_eq, elem64, hi]
    congr 3 <;> bv_omega
  · simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_other, ne_eq]

/-- After q rounds of the first loop, begun from s. -/
structure f64r_I (E : Env) (s : State) (q : Nat) (u : State) : Prop where
  pc : u.pc = 0x28
  cnt : u.r 15 = BitVec.ofNat 64 (8 * q)
  lim : u.r 16 = BitVec.ofNat 64 (8 * ((s.r 14).toNat / 8))
  a : u.r 12 = s.r 12 + BitVec.ofNat 64 (8 * (8 * q))
  b : u.r 13 = s.r 13 + BitVec.ofNat 64 (8 * (8 * q))
  same : Same [10, 12, 13, 15, 16] s u
  acc : ∀ k < 8, f64r_acc u k = lanes E.add64 0 (fun j => E.mul64 (elem64 s.mem (s.r 12) j) (elem64 s.mem (s.r 13) j)) 8 k q

theorem f64r_first (E : Env) (s : State) (hp : s.pc = 0) : ∃ t, Go (f64r E) s t ∧ f64r_I E s 0 t := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 10 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, ?_, ?_, ?_, ⟨rfl, fun q hq => ?_⟩, fun k hk => ?_⟩
  · show r 14 &&& _ = _
    rw [mask (r 14) _ 3 (by decide)]
    congr 1
    dsimp only
    omega
  · show r 12 = r 12 + 0#64; simp
  · show r 13 = r 13 + 0#64; simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.set, State.keep, State.sse, State.vec, State.cmp, State.jump, put, hq]
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    unfold f64r_acc
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := omega) only [State.vec, put_same, put_other, lane_zero, lanes, State.keep, ne_eq]

theorem f64r_loop (E : Env) (s : State) (q : Nat) (u : State) (hq : q < (s.r 14).toNat / 8) (h : f64r_I E s q u) : ∃ t, Go (f64r E) u t ∧ f64r_I E s (q + 1) t := by
  have hn := (s.r 14).isLt
  have enter : ∃ t, Go (f64r E) u t ∧ t.pc = 0x2c ∧ t.r = u.r ∧ t.v = u.v ∧ t.mem = u.mem := by
    have hlt : (u.r 15).ult (u.r 16) = true := by rw [h.cnt, h.lim, ult_ofNat (by omega) (by omega)]; simp; omega
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .at 0x28 h.pc rfl ?_
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, hlt, h.pc], rfl, rfl, rfl⟩
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := enter
  have c0 : t0.r 12 = s.r 12 + BitVec.ofNat 64 (8 * (8 * q)) ∧ t0.r 13 = s.r 13 + BitVec.ofNat 64 (8 * (8 * q)) := by rw [r0]; exact ⟨h.a, h.b⟩
  obtain ⟨t1, g1, p1, r1, m1, a1, k1⟩ := f64r_b0 E t0 _ _ q c0 p0
  have a1 := a1 0 (by omega)
  have c1 := c0; rw [← r1] at c1
  obtain ⟨t2, g2, p2, r2, m2, a2, k2⟩ := f64r_b1 E t1 _ _ q c1 p1
  have a2 := a2 0 (by omega)
  have c2 := c1; rw [← r2] at c2
  obtain ⟨t3, g3, p3, r3, m3, a3, k3⟩ := f64r_b2 E t2 _ _ q c2 p2
  have a3 := a3 0 (by omega)
  have c3 := c2; rw [← r3] at c3
  obtain ⟨t4, g4, p4, r4, m4, a4, k4⟩ := f64r_b3 E t3 _ _ q c3 p3
  have a4 := a4 0 (by omega)
  have c4 := c3; rw [← r4] at c4
  obtain ⟨t5, g5, p5, r5, m5, a5, k5⟩ := f64r_b4 E t4 _ _ q c4 p4
  have a5 := a5 0 (by omega)
  have c5 := c4; rw [← r5] at c5
  obtain ⟨t6, g6, p6, r6, m6, a6, k6⟩ := f64r_b5 E t5 _ _ q c5 p5
  have a6 := a6 0 (by omega)
  have c6 := c5; rw [← r6] at c6
  obtain ⟨t7, g7, p7, r7, m7, a7, k7⟩ := f64r_b6 E t6 _ _ q c6 p6
  have a7 := a7 0 (by omega)
  have c7 := c6; rw [← r7] at c7
  obtain ⟨t8, g8, p8, r8, m8, a8, k8⟩ := f64r_b7 E t7 _ _ q c7 p7
  have a8 := a8 0 (by omega)
  have c8 := c7; rw [← r8] at c8
  have m9 := (((((((m8.trans m7).trans m6).trans m5).trans m4).trans m3).trans m2).trans m1).trans m0
  have r9 := (((((((r8.trans r7).trans r6).trans r5).trans r4).trans r3).trans r2).trans r1).trans r0
  have g := (((((((g0.trans g1).trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8
  have last : ∃ t, Go (f64r E) t8 t ∧ t.pc = 0x28 ∧ t.r 12 = t8.r 12 + 64 ∧ t.r 13 = t8.r 13 + 64 ∧ t.r 15 = t8.r 15 + 8 ∧ t.r 16 = t8.r 16 ∧ Same [10, 12, 13, 15, 16] t8 t ∧ t.v = t8.v := by
    obtain ⟨pc, r, v, fl, m⟩ := t8
    cases p8
    refine ⟨?t9, ?g9, ?p9⟩
    case g9 =>
      iterate 4 refine .step rfl ?_
      exact .refl _
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, fun q hq => ?_⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [State.keep, put, hq]
  obtain ⟨t, g9, l1, l2, l3, l4, l5, l6, l7⟩ := last
  refine ⟨t, g.trans g9, l1, ?_, ?_, ?_, ?_, h.same.trans ⟨l6.mem.trans m9, fun q hq => (l6.r q hq).trans (congrFun r9 q)⟩, fun k hk => ?_⟩
  · rw [l4, r9, h.cnt]; bv_omega
  · rw [l5, r9, h.lim]
  · rw [l2, c8.1, BitVec.add_assoc]; congr 1; bv_omega
  · rw [l3, c8.2, BitVec.add_assoc]; congr 1; bv_omega
  · have hk' := h.acc k hk
    simp only [f64r_acc, lanes] at hk' ⊢
    rw [← hk', ← v0, l7]
    have m0 := m0.trans h.same.mem
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [k1, k2, k3, k4, k5, k6, k7, k8, a1, a2, a3, a4, a5, a6, a7, a8, m1, m2, m3, m4, m5, m6, m7, m0, ne_eq, Nat.add_zero]

theorem f64r_leave (E : Env) (s u : State) (h : f64r_I E s ((s.r 14).toNat / 8) u) : ∃ t, Go (f64r E) u t ∧ t.pc = 0xbc ∧ t.r = u.r ∧ t.v = u.v ∧ t.mem = u.mem := by
  have hlt : (u.r 15).ult (u.r 16) = false := by rw [h.cnt, h.lim]; simp [BitVec.ult]
  refine ⟨?t0, ?g0, ?p0⟩
  case g0 =>
    refine .at 0x28 h.pc rfl ?_
    exact .refl _
  refine ⟨by simp [State.cmp, State.jump, hlt, h.pc], rfl, rfl, rfl⟩

theorem f64r_sum (E : Env) (s : State) (hp : s.pc = 0xbc) : ∃ t, Go (f64r E) s t ∧ t.pc = 0xd8 ∧ t.r = s.r ∧ t.mem = s.mem ∧
    lane 64 (t.v 0) 0 = E.add64 (E.add64 (E.add64 (f64r_acc s 0) (f64r_acc s 4)) (E.add64 (f64r_acc s 2) (f64r_acc s 6))) (E.add64 (E.add64 (f64r_acc s 1) (f64r_acc s 5)) (E.add64 (f64r_acc s 3) (f64r_acc s 7))) := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  refine ⟨?t, ?g, ?p⟩
  case g =>
    iterate 7 refine .step rfl ?_
    exact .refl _
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp (disch := omega) only [↓sse_v, ↓sse_r, ↓sse_mem, ↓set_v, ↓set_r, ↓set_mem, ↓lane_sse', State.vec, put_same, put_other, lane_mk, f64r_acc, ne_eq, ↓reduceIte, Nat.reduceDiv, Nat.reduceMod]

/-- After j elements of what is left, from element i on, x being the sum before. -/
structure f64r_J (E : Env) (s : State) (i : Nat) (x : BitVec 64) (j : Nat) (u : State) : Prop where
  pc : u.pc = 0xd8
  cnt : u.r 15 = BitVec.ofNat 64 (i + j)
  a : u.r 12 = s.r 12 + BitVec.ofNat 64 (8 * (i + j))
  b : u.r 13 = s.r 13 + BitVec.ofNat 64 (8 * (i + j))
  same : Same [10, 12, 13, 15, 16] s u
  acc : lane 64 (u.v 0) 0 = rest E.add64 x (fun j => E.mul64 (elem64 s.mem (s.r 12) j) (elem64 s.mem (s.r 13) j)) i j

theorem f64r_left (E : Env) (s : State) (i : Nat) (x : BitVec 64) (q : Nat) (u : State) (hq : q < (s.r 14).toNat - i) (h : f64r_J E s i x q u) : ∃ t, Go (f64r E) u t ∧ f64r_J E s i x (q + 1) t := by
  have hn := (s.r 14).isLt
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hlt : (u.r 15).ult (u.r 14) = true := by
    rw [h2, h5.r 14 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hm := h5.mem
  have enter : ∃ t, Go (f64r E) u t ∧ t.pc = 0xdc ∧ t.r = u.r ∧ t.v = u.v ∧ t.mem = u.mem := by
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .at 0xd8 h1 rfl ?_
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, hlt, h1], rfl, rfl, rfl⟩
  obtain ⟨t0, g0, p0, r0, v0, m0⟩ := enter
  have body : ∃ t, Go (f64r E) t0 t ∧ f64r_J E s i x (q + 1) t := by
    rw [← r0] at h2 h3 h4
    have h5 : Same [10, 12, 13, 15, 16] s t0 := ⟨m0.trans h5.mem, fun q hq => (congrFun r0 q).trans (h5.r q hq)⟩
    rw [← v0] at h6
    obtain ⟨pc, r, v, fl, m⟩ := t0
    cases p0
    simp only at h2 h3 h4 h6
    cases h5.mem
    refine ⟨?t1, ?g1, ?p1⟩
    case g1 =>
      iterate 8 refine .step rfl ?_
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

/-- The loop of `dot` over f64 on RISC-V, wherever it is run from: a2 and a3 hold where the elements of a and b begin, a4 how many there are. It comes to its end;
a0 is `dot64` of them, whatever the operations on numbers with a point give; the memory is as it was, and all registers but a0, a2, a3, a5, a6 and those for numbers with a point. -/
theorem dot_f64_rv (E : Env) (s : State) (hp : s.pc = 0) :
    ∃ t, Go (f64r E) s t ∧ t.pc = 256 ∧ t.r 10 = dot64 E s.mem (s.r 12) (s.r 13) (s.r 14).toNat ∧ t.mem = s.mem ∧ ∀ q, q ∉ [10, 12, 13, 15, 16] → t.r q = s.r q := by
  obtain ⟨t0, g0, h0⟩ := f64r_first E s hp
  obtain ⟨t1, g1, h1⟩ := loop (f64r_I E s) _ (fun q u hq h => f64r_loop E s q u hq h) ((s.r 14).toNat / 8) (Nat.le_refl _) t0 h0
  obtain ⟨t2, g2, p2, r2, v2, m2⟩ := f64r_leave E s t1 h1
  obtain ⟨t3, g3, p3, r3, m3, h3⟩ := f64r_sum E t2 p2
  have e : ∀ k < 8, f64r_acc t2 k = lanes E.add64 0 (fun j => E.mul64 (elem64 s.mem (s.r 12) j) (elem64 s.mem (s.r 13) j)) 8 k ((s.r 14).toNat / 8) := fun k hk => by rw [← h1.acc k hk]; simp only [f64r_acc, v2]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega)] at h3
  have r3 := r3.trans r2
  obtain ⟨t4, g4, h4⟩ := loop (f64r_J E s (8 * ((s.r 14).toNat / 8)) _) _ (fun q u hq h => f64r_left E s _ _ q u hq h) ((s.r 14).toNat - 8 * ((s.r 14).toNat / 8)) (Nat.le_refl _) t3
    ⟨p3, by rw [r3, h1.cnt]; rfl, by rw [r3, h1.a]; rfl, by rw [r3, h1.b]; rfl, ⟨(m3.trans m2).trans h1.same.mem, fun q hq => (congrFun r3 q).trans (h1.same.r q hq)⟩, h3⟩
  have g := (((g0.trans g1).trans g2).trans g3).trans g4
  have hlt : (t4.r 15).ult (t4.r 14) = false := by
    have hn := (s.r 14).isLt
    rw [h4.cnt, h4.same.r 14 (by decide)]; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have fin : ∃ t, Go (f64r E) t4 t ∧ t.pc = 256 ∧ t.r 10 = lane 64 (t4.v 0) 0 ∧ t.mem = t4.mem ∧ ∀ q, q ∉ [10, 12, 13, 15, 16] → t.r q = t4.r q := by
    have h1 := h4.pc
    refine ⟨?t0, ?g0, ?p0⟩
    case g0 =>
      refine .at 0xd8 h1 rfl ?_
      refine .at 0xfc (by simp [State.cmp, State.jump, hlt]) rfl ?_
      exact .refl _
    refine ⟨by simp [State.cmp, State.jump, State.keep, hlt], ?_, rfl, fun q hq => ?_⟩
    · simp only [State.keep, State.cmp, State.jump, put_same]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [State.keep, State.cmp, State.jump, put, hq]
  obtain ⟨t5, g5, p5, x5, m5, r5⟩ := fin
  exact ⟨t5, g.trans g5, p5, by rw [x5, h4.acc]; rfl, m5.trans h4.same.mem, fun q hq => (r5 q hq).trans (h4.same.r q hq)⟩

end Ki.Vec
