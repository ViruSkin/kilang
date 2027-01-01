import Ki.Code.Loops
import Ki.Code.Talks
import Ki.Code.Move
/-!
The pieces for `dot` and for printing are run instruction by instruction, and what comes of it is what `step` says of them (`dot_follows`, `print_follows`): so `run_right` holds for a machine that runs
their instructions. Their bytes are those of `ops` (`loop_bytes`, `prints_bytes`).
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Code

/-- The instructions of a piece that prints, how it calls the kernel, how many bytes it has, and how many bytes under the stack pointer it uses. -/
def printOf : Mach → Job → Option (Vec.Code × Vec.Os × Nat × Nat)
  | .x86, .u64 => some (Vec.printU64X, Vec.osX.on [65, 113], 139, 48)
  | .x86, .i64 => some (Vec.printI64X, Vec.osX.on [78, 126], 152, 48)
  | .x86, .str => some (Vec.printStrX, Vec.osX.on [17, 65, 113, 161], 187, 32)
  | .arm, .u64 => some (Vec.printU64A, Vec.osA.on [88, 152], 188, 48)
  | .arm, .i64 => some (Vec.printI64A, Vec.osA.on [104, 168], 204, 48)
  | .arm, .str => some (Vec.printStrA, Vec.osA.on [16, 80, 140, 204], 240, 32)
  | .rv, .u64 => some (Vec.printU64R, Vec.osR.on [84, 152], 192, 48)
  | .rv, .i64 => some (Vec.printI64R, Vec.osR.on [96, 164], 204, 48)
  | .rv, .str => some (Vec.printStrR, Vec.osR.on [16, 84, 148, 216], 256, 32)
  | _, _ => none

/-! ### The bytes -/

def nameOf : Mach → Job → String
  | .x86, .i8 => "dot-i8" | .x86, .f32 => "dot-f32" | .x86, .f64 => "dot-f64" | .x86, .q8 => "dot-q8" | .x86, .q4 => "dot-q4" | .x86, .gguf => "dot-gguf" | .x86, .q2k => "dot-q2k" | .x86, .q45k => "dot-q45k" | .x86, .q6k => "dot-q6k" | .x86, .q1k => "dot-q1k" | .x86, .q20 => "dot-q20" | .x86, .axpby => "axpby" | .x86, .vaxpby => "vaxpby" | .x86, .copy => "copy" | .x86, .move => "move" | .x86, .fill => "fill"
  | .x86, .str => "print-str" | .x86, .u64 => "print-u64" | .x86, .i64 => "print-i64"
  | .arm, .i8 => "arm dot-i8" | .arm, .f32 => "arm dot-f32" | .arm, .f64 => "arm dot-f64" | .arm, .q8 => "arm dot-q8" | .arm, .q4 => "arm dot-q4" | .arm, .gguf => "arm dot-gguf" | .arm, .q2k => "arm dot-q2k" | .arm, .q45k => "arm dot-q45k" | .arm, .q6k => "arm dot-q6k" | .arm, .q1k => "arm dot-q1k" | .arm, .q20 => "arm dot-q20" | .arm, .axpby => "arm axpby" | .arm, .vaxpby => "arm vaxpby" | .arm, .copy => "arm copy" | .arm, .move => "arm move" | .arm, .fill => "arm fill"
  | .arm, .str => "arm print-str" | .arm, .u64 => "arm print-u64" | .arm, .i64 => "arm print-i64"
  | .rv, .i8 => "rv dot-i8" | .rv, .f32 => "rv dot-f32" | .rv, .f64 => "rv dot-f64" | .rv, .q8 => "rv dot-q8" | .rv, .q4 => "rv dot-q4" | .rv, .gguf => "rv dot-gguf" | .rv, .q2k => "rv dot-q2k" | .rv, .q45k => "rv dot-q45k" | .rv, .q6k => "rv dot-q6k" | .rv, .q1k => "rv dot-q1k" | .rv, .q20 => "rv dot-q20" | .rv, .axpby => "rv axpby" | .rv, .vaxpby => "rv vaxpby" | .rv, .copy => "rv copy" | .rv, .move => "rv move" | .rv, .fill => "rv fill"
  | .rv, .str => "rv print-str" | .rv, .u64 => "rv print-u64" | .rv, .i64 => "rv print-i64"
theorem ops_names : (ops.all fun f => match jobs.lookup f.name with
    | some (M, j) => ((ops.find? (·.name = nameOf M j)).map (·.code)) == some f.code
    | none => true) = true := by decide +kernel
theorem job_bytes {i : Nat} {M : Mach} {j : Job} (h : jobOf i = some (M, j)) : ∃ f, ops[i - 4]? = some f ∧ ((ops.find? (·.name = nameOf M j)).map (·.code)) = some f.code := by
  unfold jobOf at h
  split at h
  · cases h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨f, h1, h2⟩ := h
  have := List.all_eq_true.1 ops_names f (List.mem_of_getElem? h1)
  rw [h2] at this
  exact ⟨f, h1, by simpa using this⟩

/-- The instructions of a loop stand one behind the other from 0 to e, and their bytes are those that `ki-check` looks for. -/
theorem loop_bytes {E : Vec.Env} {i : Nat} {M : Mach} {j : Job} (h : jobOf i = some (M, j)) {l : Vec.Code} {e : Nat} (hl : loopOf E M j = some (l, e)) :
    l.fits 0 e = true ∧ ∃ f, ops[i - 4]? = some f ∧ f.code = l.bytes := by
  obtain ⟨f, h1, h2⟩ := job_bytes h
  suffices H : l.fits 0 e = true ∧ ((ops.find? (·.name = nameOf M j)).map (·.code)) = some l.bytes from ⟨H.1, f, h1, Option.some.inj (h2.symm.trans H.2)⟩
  cases M <;> cases j <;> simp only [loopOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;> obtain ⟨rfl, rfl⟩ := hl
  · exact Vec.i8x_bytes E
  · exact Vec.f32x_bytes E
  · exact Vec.f64x_bytes E
  · exact Vec.q8x_bytes E
  · exact Vec.q4x_bytes E
  · exact Vec.ggx_bytes E
  · exact Vec.qkx_bytes E
  · exact Vec.q5x_bytes E
  · exact Vec.q6x_bytes E
  · exact Vec.q1x_bytes E
  · exact Vec.q20x_bytes E
  · exact Vec.i8a_bytes
  · exact Vec.f32a_bytes E
  · exact Vec.f64a_bytes E
  · exact Vec.q8a_bytes E
  · exact Vec.q4a_bytes E
  · exact Vec.gga_bytes E
  · exact Vec.i8r_bytes
  · exact Vec.f32r_bytes E
  · exact Vec.f64r_bytes E
  · exact Vec.q8r_bytes E
  · exact Vec.q4r_bytes E
  · exact Vec.ggr_bytes E
theorem prints_bytes {i : Nat} {M : Mach} {j : Job} (h : jobOf i = some (M, j)) {l : Vec.Code} {o : Vec.Os} {e n : Nat} (hl : printOf M j = some (l, o, e, n)) :
    l.fits 0 e = true ∧ ∃ f, ops[i - 4]? = some f ∧ f.code = l.bytes := by
  obtain ⟨f, h1, h2⟩ := job_bytes h
  suffices H : l.fits 0 e = true ∧ ((ops.find? (·.name = nameOf M j)).map (·.code)) = some l.bytes from ⟨H.1, f, h1, Option.some.inj (h2.symm.trans H.2)⟩
  cases M <;> cases j <;> simp only [printOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
  · exact Vec.printStrX_bytes
  · exact Vec.printU64X_bytes
  · exact Vec.printI64X_bytes
  · exact Vec.printStrA_bytes
  · exact Vec.printU64A_bytes
  · exact Vec.printI64A_bytes
  · exact Vec.printStrR_bytes
  · exact Vec.printU64R_bytes
  · exact Vec.printI64R_bytes

/-! ### Where a piece begins -/

variable {code : Nat → Option (Ins × Nat)} {k : Stack} {s t : State} {i nx : Nat}

/-- A piece that may not be run is the end of what is said. -/
theorem may_run (hc : code s.pc = some (.piece i, nx)) : Ends code k s ∨ (k.lim + 256 ≤ (s.r 4).toNat ∧ (s.r 4).toNat ≤ k.top ∧ k.calm i s.mem (s.words i) = true) := by
  by_cases h1 : (s.r 4).toNat < k.lim + 256
  · left; intro w u h
    unfold step at h
    simp only [show (s.in w).pc = s.pc from rfl, hc, in_r] at h
    exact Out.noConfusion ((ite_eq_left h1).symm.trans h)
  by_cases h2 : k.top < (s.r 4).toNat ∨ k.calm i s.mem (s.words i) = false
  · left; intro w u h
    unfold step at h
    simp only [show (s.in w).pc = s.pc from rfl, hc, in_r] at h
    exact Out.noConfusion ((ite_eq_left h2).symm.trans ((ite_eq_right h1).symm.trans h))
  simp only [not_or, Bool.not_eq_false] at h2
  exact .inr ⟨by omega, by omega, h2.2⟩

theorem words_of {M : Mach} {j : Job} {c : Bool} {u : Vec.State} (h : jobOf i = some (M, j)) (a : Enter M c s u) : s.words i = (argsOf M j).map u.r := by
  have ⟨h1, h2, _⟩ := job_facts h
  unfold State.words
  rw [h1, List.map_map]
  exact List.map_congr_left fun q hq => (a.regs q (h2 q hq)).symm

theorem good_of {M : Mach} {j : Job} {u : Vec.State} (h : jobOf i = some (M, j)) (a : Enter M (cells i) s u) (r : k.lim + 256 ≤ (s.r 4).toNat ∧ (s.r 4).toNat ≤ k.top ∧ k.calm i s.mem (s.words i) = true) :
    Alike j s.mem u.mem (s.words i) ∧ Good k M j (cells i) u := by
  obtain ⟨r1, r2, r3⟩ := r
  obtain ⟨f1, f2, f3, f4⟩ := M.facts
  unfold Stack.calm at r3
  rw [h] at r3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r3
  obtain ⟨⟨r3, r4⟩, r5⟩ := r3
  have al : Alike j s.mem u.mem (s.words i) := fun p hp n hn => a.mem _ (by
    cases hx : cells i
    · rfl
    · rw [(r5 p hp).2 hx n hn]; rfl)
  refine ⟨al, a.pc, by rw [a.regs _ f1, f3]; exact ⟨r1, r2⟩, by rw [← words_of h a, takes_same al]; exact r3, ?_⟩
  rw [← words_of h a, reads_same al]
  exact fun p hp n hn => ⟨fun x => (r5 p hp).1 ⟨n, hn, by omega, x.2⟩, fun x => (r5 p hp).2 x n hn⟩

/-! ### `dot` -/

theorem loop_ends {E : Vec.Env} {M : Mach} {j : Job} {l : Vec.Code} {e : Nat} (h : loopOf E M j = some (l, e)) : l.at e = none := by
  cases M <;> cases j <;> simp only [loopOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl
theorem go_one {c : Vec.Code} {s u v : Vec.State} (g : Vec.Go c s u) (h : Vec.Go c s v) (hu : c.at u.pc = none) (hv : c.at v.pc = none) : u = v := by
  obtain ⟨n, g⟩ := g
  obtain ⟨m, h⟩ := h
  rcases Nat.le_total n m with l | l
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Vec.run_add, g, Vec.run_none hu] at h; exact h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Vec.run_add, h, Vec.run_none hv] at g; exact g.symm

theorem loop_made {E : Vec.Env} {M : Mach} {j : Job} {x} (hj : jobOf i = some (M, j)) (h : loopOf E M j = some x) (m : Mem) (as : List W) : m.made i as = m.byte := by
  unfold Mem.made; rw [hj]
  cases j <;> first | rfl | (cases M <;> cases h)
theorem print_made {M : Mach} {j : Job} {x} (hj : jobOf i = some (M, j)) (h : printOf M j = some x) (m : Mem) (as : List W) : m.made i as = m.byte := by
  unfold Mem.made; rw [hj]
  cases j <;> first | rfl | (cases M <;> cases h)

/-- The machine is before a loop of `dot` (s, u), runs its instructions up to its end (v, t): that is what `step` says of the piece, in some world. -/
theorem dot_follows {M : Mach} {j : Job} {u v : Vec.State} {l : Vec.Code} {e : Nat} (hc : code s.pc = some (.piece i, nx)) (low : guard ≤ k.lim) (hj : jobOf i = some (M, j))
    (hl : loopOf s.mem.io.fp M j = some (l, e)) (a : Enter M (cells i) s u) (g : Vec.Go l u v) (hv : v.pc = e) (z : Leave M (cells i) e nx v s t (s.mem.asked i (s.words i)).io) : Follows code k s t := by
  rcases may_run hc with r | r
  · exact .inr r
  have ⟨al, G⟩ := good_of hj a r
  obtain ⟨f1, f2, f3, f4⟩ := M.facts
  have hw := (job_facts hj).2.2.2
  rw [cells_of hj] at G
  obtain ⟨v', b, g', pv, h1, h2, h3⟩ := loop_sums hl G
  obtain rfl := go_one g g' (by rw [hv]; exact loop_ends hl) (by rw [pv]; exact loop_ends hl)
  rw [← words_of hj a, sum_same _ _ al] at h2
  refine piece_real hc low a z (job_late hj) (fun h => by rw [hw] at h; cases h) ⟨h1, ⟨b, ?_⟩, fun x hx h _ => ((h3 x (by rw [← cells_of hj]; exact hx) h).trans (a.mem x hx)).trans (congrFun (loop_made hj hl _ _) x).symm⟩
  unfold Right
  simp only [hj, Option.bind_some, h2]
  exact (sum_out hj h2).symm

/-! ### `axpby`, `vaxpby` and `copy` -/

/-- The instructions of a loop that changes an array, and how many bytes they are. -/
def moveOf (E : Vec.Env) : Mach → Job → Option (Vec.Code × Nat)
  | .x86, .axpby => some (Vec.axx E, 105)
  | .arm, .axpby => some (Vec.axa E, 112)
  | .rv, .axpby => some (Vec.axr E, 52)
  | .x86, .vaxpby => some (Vec.vax E, 113)
  | .arm, .vaxpby => some (Vec.vaa E, 128)
  | .rv, .vaxpby => some (Vec.var E, 56)
  | .x86, .copy => some (Vec.cpx E, 49)
  | .x86, .move => some (Vec.mvx E, 55)
  | .x86, .fill => some (Vec.flx E, 15)
  | .arm, .copy => some (Vec.cpa, 60)
  | .arm, .move => some (Vec.mva, 60)
  | .arm, .fill => some (Vec.fla, 16)
  | .rv, .copy => some (Vec.cpr, 28)
  | .rv, .move => some (Vec.mvr, 76)
  | .rv, .fill => some (Vec.flr, 20)
  | _, _ => none
theorem move_bytes {E : Vec.Env} {M : Mach} {j : Job} {l : Vec.Code} {e : Nat} (h : jobOf i = some (M, j)) (hl : moveOf E M j = some (l, e)) : l.fits 0 e = true ∧ ∃ f, ops[i - 4]? = some f ∧ f.code = l.bytes := by
  obtain ⟨f, h1, h2⟩ := job_bytes h
  suffices H : l.fits 0 e = true ∧ ((ops.find? (·.name = nameOf M j)).map (·.code)) = some l.bytes from ⟨H.1, f, h1, Option.some.inj (h2.symm.trans H.2)⟩
  cases M <;> cases j <;> cases hl
  · exact Vec.axx_bytes E
  · exact Vec.vax_bytes E
  · exact Vec.cpx_bytes E
  · exact Vec.mvx_bytes E
  · exact Vec.flx_bytes E
  · exact Vec.axa_bytes E
  · exact Vec.vaa_bytes E
  · exact Vec.cpa_bytes E
  · exact Vec.mva_bytes E
  · exact Vec.fla_bytes E
  · exact Vec.axr_bytes E
  · exact Vec.var_bytes E
  · exact Vec.cpr_bytes E
  · exact Vec.mvr_bytes E
  · exact Vec.flr_bytes E
theorem move_ends {E : Vec.Env} {M : Mach} {j : Job} {l : Vec.Code} {e : Nat} (hl : moveOf E M j = some (l, e)) : l.at e = none := by cases M <;> cases j <;> cases hl <;> rfl
theorem move_cells {E : Vec.Env} {M : Mach} {j : Job} {l : Vec.Code} {e : Nat} (hj : jobOf i = some (M, j)) (hl : moveOf E M j = some (l, e)) : cells i = false :=
  (cells_of hj).trans (by cases M <;> cases j <;> first | rfl | cases hl)
theorem move_sum {E : Vec.Env} {M : Mach} {j : Job} {x} (hl : moveOf E M j = some x) (m : W → BitVec 8) (as : List W) : Job.sum E false m M j as = none := by
  cases M <;> cases j <;> first | (cases hl; done) | simp [Job.sum]
theorem move_top {E : Vec.Env} {M : Mach} {j : Job} {x} (hl : moveOf E M j = some x) : j.top = (63, false) := by cases M <;> cases j <;> first | (cases hl; done) | rfl
/-- The parts that `move` and `fill` look at lie apart from the stack: so they are not the whole memory. -/
theorem move_room {p y x n : W} (h : k.lim + 256 ≤ p.toNat ∧ p.toNat ≤ k.top) (r : ∀ q ∈ Job.reads m .move [y, x, n], ∀ i < q.2, ¬ (k.lim ≤ (q.1 + BitVec.ofNat 64 i).toNat ∧ (q.1 + BitVec.ofNat 64 i).toNat < k.top) ∧ (false = true → cell (q.1 + BitVec.ofNat 64 i) = false)) :
    8 * n.toNat ≤ (y - x).toNat ∨ (y - x).toNat + 8 * n.toNat ≤ 2 ^ 64 := by
  simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
  have h1 : (p - 1).toNat = p.toNat - 1 := by bv_omega
  by_cases c : (p - 1 - y).toNat < 8 * n.toNat
  · have := (r.1 _ c).1; rw [show y + BitVec.ofNat 64 (p - 1 - y).toNat = p - 1 by bv_omega] at this; omega
  by_cases d : (p - 1 - x).toNat < 8 * n.toNat
  · have := (r.2 _ d).1; rw [show x + BitVec.ofNat 64 (p - 1 - x).toNat = p - 1 by bv_omega] at this; omega
  bv_omega
theorem fill_room {p y v n : W} (h : k.lim + 256 ≤ p.toNat ∧ p.toNat ≤ k.top) (r : ∀ q ∈ Job.reads m .fill [y, n, v], ∀ i < q.2, ¬ (k.lim ≤ (q.1 + BitVec.ofNat 64 i).toNat ∧ (q.1 + BitVec.ofNat 64 i).toNat < k.top) ∧ (false = true → cell (q.1 + BitVec.ofNat 64 i) = false)) :
    8 * n.toNat ≤ 2 ^ 64 := by
  simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at r
  have h1 : (p - 1).toNat = p.toNat - 1 := by bv_omega
  by_cases c : (p - 1 - y).toNat < 8 * n.toNat
  · have := (r _ c).1; rw [show y + BitVec.ofNat 64 (p - 1 - y).toNat = p - 1 by bv_omega] at this; omega
  omega
theorem move_runs {E : Vec.Env} {M : Mach} {j : Job} {l : Vec.Code} {e : Nat} {u : Vec.State} (hl : moveOf E M j = some (l, e)) (g : Good k M j false u) : ∃ v, Vec.Go l u v ∧ v.pc = e ∧
    (∀ q, M.has q = true → held (M.reg q) = true → v.r q = u.r q) ∧ v.mem = Job.makes E u.mem j ((argsOf M j).map u.r) := by
  have t := g.takes
  cases M <;> cases j <;> cases hl <;> simp only [argsOf, List.map_cons, List.map_nil, Job.takes, Bool.and_eq_true, decide_eq_true_eq] at t
  · obtain ⟨v, a, b, c, d⟩ := Vec.axpby_x86 E u g.pc t.1 t.2; exact ⟨v, a, b, kept .x86 d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.vaxpby_x86 E u g.pc t.1.1 t.1.2 t.2.1 t.2.2; exact ⟨v, a, b, kept .x86 d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.copy_x86 E u g.pc t.1 t.2; exact ⟨v, a, b, kept .x86 d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.move_x86 E u g.pc (move_room g.sp g.reads); exact ⟨v, a, b, kept .x86 d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.fill_x86 E u g.pc (fill_room g.sp g.reads); exact ⟨v, a, b, kept .x86 d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.axpby_arm E u g.pc t.1 t.2; exact ⟨v, a, b, kept .arm d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.vaxpby_arm E u g.pc t.1.1 t.1.2 t.2.1 t.2.2; exact ⟨v, a, b, kept .arm d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.copy_arm E u g.pc t.1 t.2; exact ⟨v, a, b, kept .arm d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.move_arm E u g.pc (move_room g.sp g.reads); exact ⟨v, a, b, kept .arm d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.fill_arm E u g.pc (fill_room g.sp g.reads); exact ⟨v, a, b, kept .arm d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.axpby_rv E u g.pc; exact ⟨v, a, b, kept .rv d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.vaxpby_rv E u g.pc; exact ⟨v, a, b, kept .rv d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.copy_rv E u g.pc; exact ⟨v, a, b, kept .rv d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.move_rv E u g.pc (move_room g.sp g.reads); exact ⟨v, a, b, kept .rv d (by decide), c⟩
  · obtain ⟨v, a, b, c, d⟩ := Vec.fill_rv E u g.pc (fill_room g.sp g.reads); exact ⟨v, a, b, kept .rv d (by decide), c⟩

/-- The machine is before such a loop and runs its instructions up to its end: that is what `step` says of the piece. The elements have changed as `Job.makes` says, and nothing else. -/
theorem move_follows {M : Mach} {j : Job} {u v : Vec.State} {l : Vec.Code} {e : Nat} (hc : code s.pc = some (.piece i, nx)) (low : guard ≤ k.lim) (hj : jobOf i = some (M, j)) (hl : moveOf s.mem.io.fp M j = some (l, e))
    (a : Enter M (cells i) s u) (g : Vec.Go l u v) (hv : v.pc = e)
    (z : Leave M (cells i) e nx v s t (s.mem.asked i (s.words i)).io) : Follows code k s t := by
  rcases may_run hc with r | r
  · exact .inr r
  have ⟨al, G⟩ := good_of hj a r
  have hw := (job_facts hj).2.2.2
  have hcell : cells i = false := move_cells hj hl
  have mu : u.mem = s.mem.byte := funext fun x => a.mem x (by rw [hcell]; rfl)
  rw [hcell] at G
  obtain ⟨v', g', pv, h1, h2⟩ := move_runs hl G
  obtain rfl := go_one g g' (by rw [hv]; exact move_ends hl) (by rw [pv]; exact move_ends hl)
  rw [← words_of hj a, mu] at h2
  refine piece_real hc low a z (job_late hj) (fun h => by rw [hw] at h; cases h) ⟨h1, ⟨false, ?_⟩, fun x _ _ _ => ?_⟩
  · unfold Right
    simp only [hj, Option.bind_some, move_sum hl]
    exact ⟨_, (full_out _ i ((job_facts hj).2.2.1.trans (move_top hl))).symm⟩
  · rw [h2]; unfold Mem.made; rw [hj]

/-! ### Printing -/

theorem far_under {p x : W} {n : Nat} (hn : n ≤ 48) (h1 : k.lim + 256 ≤ p.toNat) (h : ¬ (k.lim ≤ x.toNat ∧ x.toNat < p.toNat)) : (BitVec.ofNat 64 n).toNat ≤ (x - (p - BitVec.ofNat 64 n)).toNat := by
  have : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  generalize BitVec.ofNat 64 n = m at this ⊢
  bv_omega
theorem far_sp {p x : W} (h1 : k.lim + 256 ≤ p.toNat) (h : ¬ (k.lim ≤ x.toNat ∧ x.toNat < p.toNat)) : 16 ≤ (x - (p - 16)).toNat := by bv_omega

/-- What the pieces that print have done, all together. -/
theorem prints {M : Mach} {j : Job} {u v : Vec.State} {l : Vec.Code} {o : Vec.Os} {e n N : Nat} {out : List (BitVec 8)} {b : Bool} (hl : printOf M j = some (l, o, e, n)) (G : Good k M j false u)
    (D : Vec.Talks l o e N u out b v) : v.pc = e ∧ n ≤ 48 ∧ o.sp = M.sp ∧ (o.all.all fun q => q == M.sp || !(M.has q && held (M.reg q))) = true ∧
      ∃ text, j.text u.mem ((argsOf M j).map u.r) = some text ∧ Vec.Printed o (BitVec.ofNat 64 n) u v text out b := by
  have gp := G.pc
  have str : ∀ a : W, j = .str → (argsOf M j).map u.r = [a] → ∃ text : List (BitVec 8), Job.text u.mem .str [a] = some (text ++ [10]) ∧ Vec.Holds u.mem (a + 8) text ∧ (Vec.wd u.mem a).toNat = text.length ∧ text.length < 2 ^ 62 ∧
      ∀ i < text.length, 16 ≤ (a + 8 + BitVec.ofNat 64 i - (u.r M.sp - 16)).toNat := by
    intro a hj ha
    subst hj
    have h1 := G.takes
    have h2 := G.reads
    rw [ha] at h1 h2
    simp only [Job.takes, decide_eq_true_eq] at h1
    refine ⟨(List.range (Vec.ld u.mem a 8).toNat).map fun i => u.mem (a + 8 + BitVec.ofNat 64 i), rfl, fun i hi => by simp, by simp [Vec.wd], by simpa using h1, fun i hi => ?_⟩
    simp only [List.length_map, List.length_range] at hi
    have h3 := (h2 (a + 8, (Vec.ld u.mem a 8).toNat) (by simp [Job.reads]) i hi).1
    exact far_sp G.sp.1 fun q => h3 ⟨q.1, Nat.lt_of_lt_of_le q.2 G.sp.2⟩
  cases M <;> cases j <;> simp only [printOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
  · obtain ⟨x, h1, h2, h3, h4, h5⟩ := str _ rfl rfl
    have ⟨p, P⟩ := Vec.printStrX_talks gp h2 h3 h4 h5 D
    exact ⟨p, by decide, rfl, by decide, _, h1, P⟩
  · have ⟨p, P⟩ := Vec.printU64X_talks gp D
    exact ⟨p, by decide, rfl, by decide, _, rfl, P⟩
  · have ⟨p, P⟩ := Vec.printI64X_talks gp D
    exact ⟨p, by decide, rfl, by decide, _, rfl, P⟩
  · obtain ⟨x, h1, h2, h3, h4, h5⟩ := str _ rfl rfl
    have ⟨p, P⟩ := Vec.printStrA_talks gp h2 h3 h4 h5 D
    exact ⟨p, by decide, rfl, by decide, _, h1, P⟩
  · have ⟨p, P⟩ := Vec.printU64A_talks gp D
    exact ⟨p, by decide, rfl, by decide, _, rfl, P⟩
  · have ⟨p, P⟩ := Vec.printI64A_talks gp D
    exact ⟨p, by decide, rfl, by decide, _, rfl, P⟩
  · obtain ⟨x, h1, h2, h3, h4, h5⟩ := str _ rfl rfl
    have ⟨p, P⟩ := Vec.printStrR_talks gp h2 h3 h4 h5 D
    exact ⟨p, by decide, rfl, by decide, _, h1, P⟩
  · have ⟨p, P⟩ := Vec.printU64R_talks gp D
    exact ⟨p, by decide, rfl, by decide, _, rfl, P⟩
  · have ⟨p, P⟩ := Vec.printI64R_talks gp D
    exact ⟨p, by decide, rfl, by decide, _, rfl, P⟩

theorem print_job {M : Mach} {j : Job} {x} (h : printOf M j = some x) (E : Vec.Env) (b : Bool) (m : W → BitVec 8) (as : List W) : cellsOf M j = false ∧ j.sum E b m M as = none := by
  cases M <;> cases j <;> simp only [printOf, reduceCtorEq] at h <;> exact ⟨rfl, by simp [Job.sum]⟩

/-- The machine is before a piece that prints, and runs its instructions up to its end, whatever the kernel answers: that is what `step` says of the piece, in some world. The event is `.print` with the line, and that is
what the kernel took (out), or a part of it if one of its answers was an error (b). -/
theorem print_follows {M : Mach} {j : Job} {u v : Vec.State} {l : Vec.Code} {o : Vec.Os} {e n N : Nat} {out : List (BitVec 8)} {b : Bool} (hc : code s.pc = some (.piece i, nx)) (low : guard ≤ k.lim)
    (hj : jobOf i = some (M, j)) (hl : printOf M j = some (l, o, e, n)) (a : Enter M (cells i) s u) (D : Vec.Talks l o e N u out b v)
    (z : Leave M (cells i) e nx v s t (s.mem.asked i (s.words i)).io) :
    Ends code k s ∨ Follows code k s t ∧ ∃ text, t.mem.io.did = .print text :: s.mem.io.did ∧ out.Sublist text ∧ (b = false → out = text) := by
  rcases may_run hc with r | r
  · exact .inl r
  have ⟨al, G⟩ := good_of hj a r
  obtain ⟨f1, f2, f3, f4⟩ := M.facts
  have hw := (job_facts hj).2.2.2
  have hcell : cells i = false := (cells_of hj).trans (print_job hl s.mem.io.fp b s.mem []).1
  rw [hcell] at G
  obtain ⟨pv, hn, hsp, hall, text, ht, P⟩ := prints hl G D
  rw [← words_of hj a, text_same al] at ht
  refine .inr ⟨piece_real hc low a z (job_late hj) (fun h => by rw [hw] at h; cases h) ⟨fun q h1 h2 => ?_, ⟨false, ?_⟩, fun x _ h _ => ?_⟩, text, ?_, P.part, P.whole⟩
  · by_cases h : q = M.sp
    · subst h; have := P.sp; rw [hsp] at this; exact this
    · refine P.keeps q fun hq => ?_
      have := List.all_eq_true.1 hall q hq
      simp [h, h1, h2] at this
  · unfold Right
    simp only [hj, Option.bind_some, (print_job hl s.mem.io.fp false s.mem (s.words i)).2]
    exact ⟨_, (full_out _ i (by
      rw [(job_facts hj).2.2.1]
      cases M <;> cases j <;> simp only [printOf, reduceCtorEq] at hl <;> rfl)).symm⟩
  · rw [print_made hj hl, P.mem x (by rw [hsp]; exact far_under hn G.sp.1 h)]; exact a.mem x (by rw [hcell]; rfl)
  · rw [z.io]
    unfold Mem.asked
    simp only [hj, Option.bind_some, ht]
    rfl

end Ki.Code
