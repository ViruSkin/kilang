import Ki.Code.Pieces
import Ki.Code.DotI8
import Ki.Code.DotI8Arm
import Ki.Code.DotI8Rv
import Ki.Code.DotF32
import Ki.Code.DotF32Arm
import Ki.Code.DotF32Rv
import Ki.Code.DotF64
import Ki.Code.DotF64Arm
import Ki.Code.DotF64Rv
import Ki.Code.DotQ8
import Ki.Code.DotQ8Arm
import Ki.Code.DotQ8Rv
import Ki.Code.DotQ4
import Ki.Code.DotQ4Arm
import Ki.Code.DotQ4Rv
import Ki.Code.DotGguf
import Ki.Code.DotGgufArm
import Ki.Code.DotQ45k
import Ki.Code.DotQ6k
import Ki.Code.DotQ1
import Ki.Code.DotQ20
import Ki.Code.DotGgufRv
/-! The loops of `dot`, instruction by instruction, come to what `step` says of their pieces. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Code

/-- The instructions of a loop (`Vec.lean`), and how many bytes they are. -/
def loopOf (E : Vec.Env) : Mach → Job → Option (Vec.Code × Nat)
  | .x86, .i8 => some (Vec.i8x E, 331)
  | .x86, .f32 => some (Vec.f32x E, 274)
  | .x86, .f64 => some (Vec.f64x E, 163)
  | .x86, .q8 => some (Vec.q8x E, 457)
  | .x86, .q4 => some (Vec.q4x E, 575)
  | .x86, .gguf => some (Vec.ggx E, 1109)
  | .x86, .q2k => some (Vec.qkx E, 648)
  | .x86, .q45k => some (Vec.q5x E, 846)
  | .x86, .q6k => some (Vec.q6x E, 649)
  | .x86, .q1k => some (Vec.q1x E, 502)
  | .x86, .q20 => some (Vec.q20x E, 471)
  | .arm, .i8 => some (Vec.i8a, 92)
  | .arm, .f32 => some (Vec.f32a E, 208)
  | .arm, .f64 => some (Vec.f64a E, 140)
  | .arm, .q8 => some (Vec.q8a E, 88)
  | .arm, .q4 => some (Vec.q4a E, 112)
  | .arm, .gguf => some (Vec.gga E, 208)
  | .rv, .i8 => some (Vec.i8r, 44)
  | .rv, .f32 => some (Vec.f32r E, 192)
  | .rv, .f64 => some (Vec.f64r E, 256)
  | .rv, .q8 => some (Vec.q8r E, 100)
  | .rv, .q4 => some (Vec.q4r E, 132)
  | .rv, .gguf => some (Vec.ggr E, 400)
  | _, _ => none

/-- The registers of its words. -/
def argsOf : Mach → Job → List Nat
  | .x86, .q8 | .x86, .q4 => [7, 12, 2, 10, 6]
  | .x86, .gguf => [7, 12, 10, 6, 1, 2]
  | .x86, .q2k => [7, 12, 10, 6]
  | .x86, .q45k => [7, 12, 10, 6, 11]
  | .x86, .q6k => [7, 12, 10, 6]
  | .x86, .q1k => [7, 12, 10, 6]
  | .x86, .q20 => [7, 12, 10, 6]
  | .x86, .str | .x86, .u64 | .x86, .i64 => [0]
  | .x86, .axpby | .x86, .vaxpby => [6, 7, 8, 0, 3]
  | .x86, .fill => [6, 8, 0]
  | .x86, _ => [6, 7, 8]
  | .arm, .q8 | .arm, .q4 => [2, 3, 14, 10, 5]
  | .arm, .gguf => [2, 3, 10, 5, 14, 13]
  | .arm, .str | .arm, .u64 | .arm, .i64 => [0]
  | .arm, .axpby | .arm, .vaxpby => [2, 3, 4, 0, 1]
  | .arm, .fill => [2, 4, 0]
  | .arm, _ => [2, 3, 4]
  | .rv, .q8 | .rv, .q4 => [12, 13, 30, 6, 15]
  | .rv, .gguf => [12, 13, 6, 15, 30, 29]
  | .rv, .str | .rv, .u64 | .rv, .i64 => [10]
  | .rv, .axpby | .rv, .vaxpby => [12, 13, 14, 10, 11]
  | .rv, .fill => [12, 14, 10]
  | .rv, _ => [12, 13, 14]
def Job.top : Job → Nat × Bool
  | .i8 => (31, true)
  | .f32 | .q8 | .q4 | .gguf | .q2k | .q45k | .q6k | .q1k | .q20 => (31, false)
  | _ => (63, false)

/-- What the tables of `X86.lean` say of the pieces for `dot` and for printing: their registers, the type of their answer; and that they are none of `wilds`. -/
theorem ops_jobs : (ops.all fun p => match jobs.lookup p.name with
    | some (M, j) => p.regs == (argsOf M j).map M.reg && ((argsOf M j).all fun q => M.has q) && (p.top, p.signed) == j.top && !wilds.contains p.name
    | none => true) = true := by decide +kernel
theorem job_facts {i : Nat} {M : Mach} {j : Job} (h : jobOf i = some (M, j)) :
    pieceRegs i = (argsOf M j).map M.reg ∧ (∀ q ∈ argsOf M j, M.has q = true) ∧ pieceTop i = j.top ∧ wild i = false := by
  unfold jobOf at h
  split at h
  · cases h
  rename_i h4
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨f, h1, h2⟩ := h
  have := List.all_eq_true.1 ops_jobs f (List.mem_of_getElem? h1)
  rw [h2] at this
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at this
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := this
  exact ⟨by simp only [pieceRegs, h4, ite_false, h1, a], b, by simp only [pieceTop, h4, ite_false, h1, c], by simp only [wild, h1, d, Bool.and_false]⟩

theorem wide_out (x : BitVec 32) (i : Nat) (h : pieceTop i = (31, false)) : pieceOut i (Vec.wide x) = Vec.wide x := by
  unfold pieceOut; rw [h]
  simp only [Bool.false_eq_true, ite_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (2 ^ (31 + 1) - 1) % 2 ^ 64 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Vec.wide, BitVec.toNat_setWidth]
  have := x.isLt; omega
theorem sign_out (x : BitVec 32) (i : Nat) (h : pieceTop i = (31, true)) : pieceOut i (x.signExtend 64) = x.signExtend 64 := by
  unfold pieceOut; rw [h]
  simp only [ite_true]
  apply BitVec.eq_of_getLsbD_eq; intro n hn
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last]
  by_cases h1 : n < 32
  · have : 32 + n < 64 := by omega
    simp [hn, h1, this, show ¬ 64 ≤ n by omega]
  · have : ¬ 32 + n < 64 := by omega
    simp [hn, h1, this, show ¬ 64 ≤ n by omega]
theorem full_out (x : W) (i : Nat) (h : pieceTop i = (63, false)) : pieceOut i x = x := by
  unfold pieceOut; rw [h]
  simp only [Bool.false_eq_true, ite_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (2 ^ (63 + 1) - 1) % 2 ^ 64 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt x.isLt
theorem sum_out {i : Nat} {M : Mach} {j : Job} (h : jobOf i = some (M, j)) {E : Vec.Env} {b : Bool} {m : W → BitVec 8} {as : List W} {w : W} (e : j.sum E b m M as = some w) : pieceOut i w = w := by
  have t := (job_facts h).2.2.1
  have hw : ∀ x : BitVec 32, j.top = (31, false) → pieceOut i (Vec.wide x) = Vec.wide x := fun x q => wide_out x i (t.trans q)
  have hs : ∀ x : BitVec 32, j.top = (31, true) → pieceOut i (x.signExtend 64) = x.signExtend 64 := fun x q => sign_out x i (t.trans q)
  have hf : ∀ x : W, j.top = (63, false) → pieceOut i x = x := fun x q => full_out x i (t.trans q)
  clear t h
  unfold Job.sum at e
  split at e
  all_goals first
    | (cases e; done)
    | (injection e with e; subst e; first | rw [hw _ rfl] | rw [hs _ rfl] | rw [hf _ rfl])

/-- What is known where a piece begins that may be run (`Stack.calm`). -/
structure Good (k : Stack) (M : Mach) (j : Job) (c : Bool) (u : Vec.State) : Prop where
  pc : u.pc = 0
  sp : k.lim + 256 ≤ (u.r M.sp).toNat ∧ (u.r M.sp).toNat ≤ k.top
  takes : j.takes u.mem ((argsOf M j).map u.r) = true
  reads : ∀ p ∈ j.reads u.mem ((argsOf M j).map u.r), ∀ n < p.2, ¬ (k.lim ≤ (p.1 + BitVec.ofNat 64 n).toNat ∧ (p.1 + BitVec.ofNat 64 n).toNat < k.top) ∧
    (c = true → cell (p.1 + BitVec.ofNat 64 n) = false)

/-- The loop comes to its end, with the sum; it keeps the registers that it must, and the memory but below the stack pointer. -/
def Sums (E : Vec.Env) (k : Stack) (M : Mach) (j : Job) (c : Bool) (l : Vec.Code) (e : Nat) (u : Vec.State) : Prop :=
  ∃ v b, Vec.Go l u v ∧ v.pc = e ∧ (∀ q, M.has q = true → held (M.reg q) = true → v.r q = u.r q) ∧ j.sum E b u.mem M ((argsOf M j).map u.r) = some (v.r M.ret) ∧
    ∀ x : W, (c && cell x) = false → ¬ (k.lim ≤ x.toNat ∧ x.toNat < (u.r M.sp).toNat) → v.mem x = u.mem x

theorem far_cell {x : W} (h : cell x = false) : 4 ≤ (x - 0x7ffffc).toNat := by simpa [cell] using h
theorem kept {L : List Nat} {u v : Vec.State} (M : Mach) (h : ∀ q, q ∉ L → v.r q = u.r q) (hL : (L.all fun q => !(M.has q && held (M.reg q))) = true) :
    ∀ q, M.has q = true → held (M.reg q) = true → v.r q = u.r q := fun q h1 h2 => h q fun hq => by
  have := List.all_eq_true.1 hL q hq
  simp [h1, h2] at this
theorem far_stack {k : Stack} {p x : W} (h1 : k.lim + 256 ≤ p.toNat) (h2 : p.toNat ≤ k.top) (h : ¬ (k.lim ≤ x.toNat ∧ x.toNat < p.toNat)) : 16 ≤ (x - (p + 0xfffffffffffffff0)).toNat := by
  bv_omega

variable {E : Vec.Env} {k : Stack} {u : Vec.State}

theorem sums_i8_x86 (g : Good k .x86 .i8 true u) : Sums E k .x86 .i8 true (Vec.i8x E) 331 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_i8_x86 E u g.pc (fun j hj => far_cell ((r.1 j hj).2 trivial)) fun j hj => far_cell ((r.2 j hj).2 trivial)
  exact ⟨v, false, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
theorem sums_i8_arm (g : Good k .arm .i8 false u) : Sums E k .arm .i8 false Vec.i8a 92 u := by
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_i8_arm u g.pc
  exact ⟨v, false, a, b, kept .arm e (by decide), by rw [show v.r Mach.arm.ret = _ from c]; rfl, fun x _ _ => by rw [d]⟩
theorem sums_i8_rv (g : Good k .rv .i8 false u) : Sums E k .rv .i8 false Vec.i8r 44 u := by
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_i8_rv u g.pc
  exact ⟨v, false, a, b, kept .rv e (by decide), by rw [show v.r Mach.rv.ret = _ from c]; rfl, fun x _ _ => by rw [d]⟩

theorem sums_f32_x86 (g : Good k .x86 .f32 false u) : Sums E k .x86 .f32 false (Vec.f32x E) 274 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  have f : ∀ x : W, ¬ (k.lim ≤ x.toNat ∧ x.toNat < k.top) → 16 ≤ (x - (u.r 4 + 0xfffffffffffffff0)).toNat := fun x h => far_stack g.sp.1 g.sp.2 fun q => h ⟨q.1, Nat.lt_of_lt_of_le q.2 g.sp.2⟩
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_f32_x86 E u g.pc (fun j hj => f _ (r.1 j hj).1) fun j hj => f _ (r.2 j hj).1
  exact ⟨v, false, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x _ hx => d x (far_stack g.sp.1 g.sp.2 hx)⟩
theorem sums_f32_arm (g : Good k .arm .f32 false u) : Sums E k .arm .f32 false (Vec.f32a E) 208 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  have f : ∀ x : W, ¬ (k.lim ≤ x.toNat ∧ x.toNat < k.top) → 16 ≤ (x - (u.r 31 + 0xfffffffffffffff0)).toNat := fun x h => far_stack g.sp.1 g.sp.2 fun q => h ⟨q.1, Nat.lt_of_lt_of_le q.2 g.sp.2⟩
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_f32_arm E u g.pc (fun j hj => f _ (r.1 j hj).1) fun j hj => f _ (r.2 j hj).1
  exact ⟨v, false, a, b, kept .arm e (by decide), by rw [show v.r Mach.arm.ret = _ from c]; rfl, fun x _ hx => d x (far_stack g.sp.1 g.sp.2 hx)⟩
theorem sums_f32_rv (g : Good k .rv .f32 false u) : Sums E k .rv .f32 false (Vec.f32r E) 192 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  have f : ∀ x : W, ¬ (k.lim ≤ x.toNat ∧ x.toNat < k.top) → 16 ≤ (x - (u.r 2 + 0xfffffffffffffff0)).toNat := fun x h => far_stack g.sp.1 g.sp.2 fun q => h ⟨q.1, Nat.lt_of_lt_of_le q.2 g.sp.2⟩
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_f32_rv E u g.pc (fun j hj => f _ (r.1 j hj).1) fun j hj => f _ (r.2 j hj).1
  exact ⟨v, false, a, b, kept .rv e (by decide), by rw [show v.r Mach.rv.ret = _ from c]; rfl, fun x _ hx => d x (far_stack g.sp.1 g.sp.2 hx)⟩

theorem sums_f64_x86 (g : Good k .x86 .f64 false u) : Sums E k .x86 .f64 false (Vec.f64x E) 163 u := by
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_f64_x86 E u g.pc
  exact ⟨v, false, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x _ _ => by rw [d]⟩
theorem sums_f64_arm (g : Good k .arm .f64 false u) : Sums E k .arm .f64 false (Vec.f64a E) 140 u := by
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_f64_arm E u g.pc
  exact ⟨v, false, a, b, kept .arm e (by decide), by rw [show v.r Mach.arm.ret = _ from c]; rfl, fun x _ _ => by rw [d]⟩
theorem sums_f64_rv (g : Good k .rv .f64 false u) : Sums E k .rv .f64 false (Vec.f64r E) 256 u := by
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_f64_rv E u g.pc
  exact ⟨v, false, a, b, kept .rv e (by decide), by rw [show v.r Mach.rv.ret = _ from c]; rfl, fun x _ _ => by rw [d]⟩

theorem far_block {a : W} {z n : Nat} (h : ∀ i < z * n, cell (a + BitVec.ofNat 64 i) = false) : ∀ k < n, ∀ i < z, 4 ≤ (a + BitVec.ofNat 64 k * BitVec.ofNat 64 z + BitVec.ofNat 64 i - 0x7ffffc).toNat := fun k hk i hi => by
  rw [at_block]; exact far_cell (h _ (in_block hk hi))

theorem sums_q8_x86 (g : Good k .x86 .q8 true u) : Sums E k .x86 .q8 true (Vec.q8x E) 457 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_q8_x86 E u g.pc (far_block fun i hi => (r.1 i hi).2 trivial) (far_block fun i hi => (r.2.1 i hi).2 trivial) (far_block fun i hi => (r.2.2.1 i hi).2 trivial) (far_block fun i hi => (r.2.2.2 i hi).2 trivial)
  exact ⟨v, false, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
theorem sums_q4_x86 (g : Good k .x86 .q4 true u) : Sums E k .x86 .q4 true (Vec.q4x E) 575 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_q4_x86 E u g.pc (far_block fun i hi => (r.1 i hi).2 trivial) (far_block fun i hi => (r.2.1 i hi).2 trivial) (far_block fun i hi => (r.2.2.1 i hi).2 trivial) (far_block fun i hi => (r.2.2.2 i hi).2 trivial)
  exact ⟨v, false, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
theorem sums_q8_arm (g : Good k .arm .q8 false u) : Sums E k .arm .q8 false (Vec.q8a E) 88 u := by
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_q8_arm E u g.pc
  exact ⟨v, false, a, b, kept .arm e (by decide), by rw [show v.r Mach.arm.ret = _ from c]; rfl, fun x _ _ => by rw [d]⟩
theorem sums_q4_arm (g : Good k .arm .q4 false u) : Sums E k .arm .q4 false (Vec.q4a E) 112 u := by
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_q4_arm E u g.pc
  exact ⟨v, false, a, b, kept .arm e (by decide), by rw [show v.r Mach.arm.ret = _ from c]; rfl, fun x _ _ => by rw [d]⟩
theorem sums_q8_rv (g : Good k .rv .q8 false u) : Sums E k .rv .q8 false (Vec.q8r E) 100 u := by
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_q8_rv E u g.pc
  exact ⟨v, false, a, b, kept .rv e (by decide), by rw [show v.r Mach.rv.ret = _ from c]; rfl, fun x _ _ => by rw [d]⟩
theorem sums_q4_rv (g : Good k .rv .q4 false u) : Sums E k .rv .q4 false (Vec.q4r E) 132 u := by
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_q4_rv E u g.pc
  exact ⟨v, false, a, b, kept .rv e (by decide), by rw [show v.r Mach.rv.ret = _ from c]; rfl, fun x _ _ => by rw [d]⟩

theorem gguf_type {ty size : W} {a b c d : W} {m : W → BitVec 8} (h : Job.gguf.takes m [a, b, c, d, size, ty] = true) :
    (ty.toNat = 2 ∨ ty.toNat = 3 ∨ ty.toNat = 8) ∧ ty = BitVec.ofNat 64 ty.toNat ∧ size = Vec.gsize ty.toNat := by
  simp only [Job.takes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, by simp, h.2⟩
  rcases h.1 with (h | h) | h <;> subst h <;> simp
theorem sums_gguf_x86 (g : Good k .x86 .gguf true u) : Sums E k .x86 .gguf true (Vec.ggx E) 1109 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  obtain ⟨t1, t2, t3⟩ := gguf_type g.takes
  have z := far_block fun i hi => (r.1 i hi).2 trivial
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at z
  obtain ⟨v, cvt, hc, a, b, c, d, e⟩ := Vec.dot_gguf_x86 E (u.r 2).toNat t1 u g.pc t2 t3 z (far_block fun i hi => (r.2.1 i hi).2 trivial) (far_block fun i hi => (r.2.2 i hi).2 trivial)
  rcases hc with hc | hc <;> subst hc
  · exact ⟨v, false, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
  · exact ⟨v, true, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
theorem sums_q2k_x86 (g : Good k .x86 .q2k true u) : Sums E k .x86 .q2k true (Vec.qkx E) 648 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  obtain ⟨v, cvt, hc, a, b, c, d, e⟩ := Vec.dot_q2k_x86 E u g.pc (fun i hi => far_cell ((r.1 i hi).2 trivial)) (fun i hi => far_cell ((r.2.1 i hi).2 trivial)) fun i hi => far_cell ((r.2.2 i hi).2 trivial)
  rcases hc with hc | hc <;> subst hc
  · exact ⟨v, false, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
  · exact ⟨v, true, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
theorem sums_q45k_x86 (g : Good k .x86 .q45k true u) : Sums E k .x86 .q45k true (Vec.q5x E) 846 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  obtain ⟨v, cvt, hc, a, b, c, d, e⟩ := Vec.dot_q45k_x86 E u g.pc (fun i hi => far_cell ((r.1 i hi).2 trivial)) (fun i hi => far_cell ((r.2.1 i hi).2 trivial)) fun i hi => far_cell ((r.2.2 i hi).2 trivial)
  rcases hc with hc | hc <;> subst hc
  · exact ⟨v, false, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
  · exact ⟨v, true, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
theorem sums_q6k_x86 (g : Good k .x86 .q6k true u) : Sums E k .x86 .q6k true (Vec.q6x E) 649 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  obtain ⟨v, cvt, hc, a, b, c, d, e⟩ := Vec.dot_q6k_x86 E u g.pc (fun i hi => far_cell ((r.1 i hi).2 trivial)) (fun i hi => far_cell ((r.2.1 i hi).2 trivial)) fun i hi => far_cell ((r.2.2 i hi).2 trivial)
  rcases hc with hc | hc <;> subst hc
  · exact ⟨v, false, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
  · exact ⟨v, true, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
theorem sums_q1k_x86 (g : Good k .x86 .q1k true u) : Sums E k .x86 .q1k true (Vec.q1x E) 502 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  obtain ⟨v, cvt, hc, a, b, c, d, e⟩ := Vec.dot_q1k_x86 E u g.pc (fun i hi => far_cell ((r.1 i hi).2 trivial)) (fun i hi => far_cell ((r.2.1 i hi).2 trivial)) fun i hi => far_cell ((r.2.2 i hi).2 trivial)
  rcases hc with hc | hc <;> subst hc
  · exact ⟨v, false, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
  · exact ⟨v, true, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
theorem sums_q20_x86 (g : Good k .x86 .q20 true u) : Sums E k .x86 .q20 true (Vec.q20x E) 471 u := by
  have r := g.reads
  simp only [Job.reads, argsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  obtain ⟨v, cvt, hc, a, b, c, d, e⟩ := Vec.dot_q20_x86 E u g.pc (fun i hi => far_cell ((r.1 i hi).2 trivial)) (fun i hi => far_cell ((r.2.1 i hi).2 trivial)) fun i hi => far_cell ((r.2.2 i hi).2 trivial)
  rcases hc with hc | hc <;> subst hc
  · exact ⟨v, false, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
  · exact ⟨v, true, a, b, kept .x86 e (by decide), by rw [show v.r Mach.x86.ret = _ from c]; rfl, fun x hx _ => d x (far_cell hx)⟩
theorem sums_gguf_arm (g : Good k .arm .gguf false u) : Sums E k .arm .gguf false (Vec.gga E) 208 u := by
  obtain ⟨t1, t2, t3⟩ := gguf_type g.takes
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_gguf_arm E (u.r 13).toNat t1 u g.pc t2 t3
  exact ⟨v, false, a, b, kept .arm e (by decide), by rw [show v.r Mach.arm.ret = _ from c]; rfl, fun x _ _ => by rw [d]⟩
theorem sums_gguf_rv (g : Good k .rv .gguf false u) : Sums E k .rv .gguf false (Vec.ggr E) 400 u := by
  obtain ⟨t1, t2, t3⟩ := gguf_type g.takes
  obtain ⟨v, a, b, c, d, e⟩ := Vec.dot_gguf_rv E (u.r 29).toNat t1 u g.pc t2 t3
  exact ⟨v, false, a, b, kept .rv e (by decide), by rw [show v.r Mach.rv.ret = _ from c]; rfl, fun x _ _ => by rw [d]⟩

/-- Whether a loop uses `cell`. -/
def cellsOf : Mach → Job → Bool
  | .x86, .i8 | .x86, .q8 | .x86, .q4 | .x86, .gguf | .x86, .q2k | .x86, .q45k | .x86, .q6k | .x86, .q1k | .x86, .q20 => true
  | _, _ => false
theorem cells_of {i : Nat} {M : Mach} {j : Job} (h : jobOf i = some (M, j)) : cells i = cellsOf M j := by
  unfold cells; rw [h]; cases M <;> cases j <;> rfl

theorem loop_sums {M : Mach} {j : Job} {l : Vec.Code} {e : Nat} (h : loopOf E M j = some (l, e)) (g : Good k M j (cellsOf M j) u) : Sums E k M j (cellsOf M j) l e u := by
  cases M <;> cases j <;> simp only [loopOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact sums_i8_x86 g
  · exact sums_f32_x86 g
  · exact sums_f64_x86 g
  · exact sums_q8_x86 g
  · exact sums_q4_x86 g
  · exact sums_gguf_x86 g
  · exact sums_q2k_x86 g
  · exact sums_q45k_x86 g
  · exact sums_q6k_x86 g
  · exact sums_q1k_x86 g
  · exact sums_q20_x86 g
  · exact sums_i8_arm g
  · exact sums_f32_arm g
  · exact sums_f64_arm g
  · exact sums_q8_arm g
  · exact sums_q4_arm g
  · exact sums_gguf_arm g
  · exact sums_i8_rv g
  · exact sums_f32_rv g
  · exact sums_f64_rv g
  · exact sums_q8_rv g
  · exact sums_q4_rv g
  · exact sums_gguf_rv g

end Ki.Code
