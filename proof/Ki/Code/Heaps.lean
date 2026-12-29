import Ki.Code.Real
import Ki.Code.HeapX86
import Ki.Code.HeapArm
import Ki.Code.HeapRv
import Ki.Code.GrowX86
import Ki.Code.GrowArm
import Ki.Code.GrowRv
/-!
The pieces for boxes and arrays, run instruction by instruction, keep the registers that `step` says they keep, and come back to where it says (`heap_follows`). That none of them writes in the part of
the stack that is in use is asked for there: what they write is in `Heap.lean`, cells and their record, and that these lie elsewhere is a matter of who made the stack.
And the main theorem for a machine that runs the instructions of the pieces: `real_right`.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Code

inductive Cells where
  | take | give | new | fill | free | grow

/-- The instructions of a piece for boxes and arrays, and how many bytes they are; t is the memory of the thread. -/
def heapOf (t : W) : Mach → Cells → Vec.Code × Nat
  | .x86, .take => (Vec.boxTakeX t, 134) | .x86, .give => (Vec.boxGiveX t, 64) | .x86, .new => (Vec.arrNewX t, 247)
  | .x86, .fill => (Vec.arrFillX, 30) | .x86, .free => (Vec.arrFreeX t, 180) | .x86, .grow => (Vec.arrGrowX t, 607)
  | .arm, .take => (Vec.boxTakeA t, 108) | .arm, .give => (Vec.boxGiveA t, 56) | .arm, .new => (Vec.arrNewA t, 228)
  | .arm, .fill => (Vec.arrFillA, 56) | .arm, .free => (Vec.arrFreeA t, 184) | .arm, .grow => (Vec.arrGrowA t, 488)
  | .rv, .take => (Vec.boxTakeR, 112) | .rv, .give => (Vec.boxGiveR, 56) | .rv, .new => (Vec.arrNewR, 228)
  | .rv, .fill => (Vec.arrFillR, 64) | .rv, .free => (Vec.arrFreeR, 176) | .rv, .grow => (Vec.arrGrowR, 476)
def heapName : Mach → Cells → String
  | .x86, .take => "box-take" | .x86, .give => "box-give" | .x86, .new => "arr-new" | .x86, .fill => "arr-fill" | .x86, .free => "arr-free" | .x86, .grow => "arr-grow"
  | .arm, .take => "arm box-take" | .arm, .give => "arm box-give" | .arm, .new => "arm arr-new" | .arm, .fill => "arm arr-fill" | .arm, .free => "arm arr-free" | .arm, .grow => "arm arr-grow"
  | .rv, .take => "rv box-take" | .rv, .give => "rv box-give" | .rv, .new => "rv arr-new" | .rv, .fill => "rv arr-fill" | .rv, .free => "rv arr-free" | .rv, .grow => "rv arr-grow"

/-- What some of the theorems of `HeapArm.lean`, `HeapRv.lean`, `GrowArm.lean` and `GrowRv.lean` ask: an element is smaller than 2^26 bytes, and the record of the cells lies under 2^64. -/
def Ready (t : W) (M : Mach) (h : Cells) (u : Vec.State) : Prop :=
  match M, h with
  | .arm, .give | .arm, .free => (Vec.wd u.mem (t + 8)).toNat + 864 < 2 ^ 64
  | .arm, .grow => (u.r 2).toNat < 2 ^ 26 ∧ ∀ y z, Vec.fit (u.r 0) (u.r 2) = some y → Vec.take t u.mem y.1 y.2 = some z →
      (Vec.wd (Vec.st8 (Vec.copyN z.2 z.1 (Vec.wd u.mem (u.r 1)) (Vec.wd u.mem (Vec.wd u.mem (u.r 1)) * u.r 2 + 8).toNat) (u.r 1) z.1) (t + 8)).toNat + 864 < 2 ^ 64
  | .rv, .give => (Vec.wd u.mem (u.r 4 + 8)).toNat + 864 < 2 ^ 64
  | .rv, .new => (u.r 11).toNat < 2 ^ 26
  | .rv, .free => (u.r 11).toNat < 2 ^ 26 ∧ (Vec.wd u.mem (u.r 4 + 8)).toNat + 864 < 2 ^ 64
  | .rv, .grow => (u.r 12).toNat < 2 ^ 26 ∧ ∀ y z, Vec.fit (u.r 10) (u.r 12) = some y → Vec.take (u.r 4) u.mem y.1 y.2 = some z →
      (Vec.wd (Vec.st8 (Vec.copyN z.2 z.1 (Vec.wd u.mem (u.r 11)) (Vec.wd u.mem (Vec.wd u.mem (u.r 11)) * u.r 12 + 8).toNat) (u.r 11) z.1) (u.r 4 + 8)).toNat + 864 < 2 ^ 64
  | _, _ => True

theorem does_keeps {α} {c : Vec.Code} {s : Vec.State} {e : Nat} {o : Option α} {P : α → Vec.State → Prop} {L : List Nat} {M : Mach} (d : Vec.Does c s e o P) (h : ∀ x u, P x u → Vec.Keeps L s u)
    (hL : (L.all fun q => !(M.has q && held (M.reg q))) = true) :
    ∃ v, Vec.Go c s v ∧ (v.pc = Vec.halted ∨ v.pc = e ∧ ∀ q, M.has q = true → held (M.reg q) = true → v.r q = s.r q) := by
  obtain ⟨v, g, d⟩ := d
  cases o with
  | none => exact ⟨v, g, .inl d⟩
  | some x => exact ⟨v, g, .inr ⟨d.1, kept M (h x v d.2) hL⟩⟩
theorem reach_keeps {c : Vec.Code} {s : Vec.State} {e : Nat} {P : Vec.State → Prop} {L : List Nat} {M : Mach} (d : Vec.Reach c s e P) (h : ∀ u, P u → Vec.Keeps L s u)
    (hL : (L.all fun q => !(M.has q && held (M.reg q))) = true) :
    ∃ v, Vec.Go c s v ∧ (v.pc = Vec.halted ∨ v.pc = e ∧ ∀ q, M.has q = true → held (M.reg q) = true → v.r q = s.r q) := by
  obtain ⟨v, g, pv, p⟩ := d
  exact ⟨v, g, .inr ⟨pv, kept M (h v p) hL⟩⟩

theorem heap_runs (t : W) (M : Mach) (h : Cells) {u : Vec.State} (hp : u.pc = 0) (r : Ready t M h u) :
    ∃ v, Vec.Go (heapOf t M h).1 u v ∧ (v.pc = Vec.halted ∨ v.pc = (heapOf t M h).2 ∧ ∀ q, M.has q = true → held (M.reg q) = true → v.r q = u.r q) := by
  cases M <;> cases h
  · exact does_keeps (Vec.box_take_x86 t u hp) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.box_give_x86 t u hp) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_new_x86 t u hp) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.arr_fill_x86 u hp) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_free_x86 t u hp) (fun _ _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_grow_x86 t u hp) (fun _ _ p => p.2.2) (by decide)
  · exact does_keeps (Vec.box_take_arm t u hp) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.box_give_arm t u hp r) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_new_arm t u hp) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.arr_fill_arm u hp) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_free_arm t u hp r) (fun _ _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_grow_arm t u hp r.1 r.2) (fun _ _ p => p.2.2) (by decide)
  · exact does_keeps (Vec.box_take_rv u hp) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.box_give_rv u hp r) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_new_rv u hp r) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.arr_fill_rv u hp) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_free_rv u hp r.1 r.2) (fun _ _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_grow_rv u hp r.1 r.2) (fun _ _ p => p.2.2) (by decide)

theorem heap_stops (t : W) (M : Mach) (h : Cells) : (heapOf t M h).1.at (heapOf t M h).2 = none ∧ (heapOf t M h).1.at Vec.halted = none := by cases M <;> cases h <;> exact ⟨rfl, rfl⟩
theorem heap_end (t : W) (M : Mach) (h : Cells) : (heapOf t M h).2 ≠ Vec.halted := by cases M <;> cases h <;> simp [heapOf, Vec.halted]

theorem ops_heap : (ops.all fun f => [Mach.x86, .arm, .rv].all fun M => [Cells.take, .give, .new, .fill, .free, .grow].all fun h =>
    f.name != heapName M h || ((ops.find? (·.name = heapName M h)).map (·.code)) == some f.code && jobs.lookup f.name == none && wilds.contains f.name && (f.top, f.signed) == (63, false)) = true := by decide +kernel
/-- Piece i is that one. -/
def heapAt (i : Nat) (M : Mach) (h : Cells) : Prop := 4 ≤ i ∧ ∃ f, ops[i - 4]? = some f ∧ f.name = heapName M h
theorem heap_facts {i : Nat} {M : Mach} {h : Cells} (H : heapAt i M h) : jobOf i = none ∧ wild i = true ∧ pieceTop i = (63, false) ∧
    ∃ f, ops[i - 4]? = some f ∧ ((ops.find? (·.name = heapName M h)).map (·.code)) = some f.code := by
  obtain ⟨h4, f, h1, h2⟩ := H
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ops_heap f (List.mem_of_getElem? h1)) M (by cases M <;> simp)) h (by cases h <;> simp)
  simp only [h2, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := this
  have h4' : ¬ i < 4 := by omega
  refine ⟨?_, ?_, ?_, f, h1, a⟩
  · unfold jobOf; rw [ite_eq_right h4', h1]; simp [h2, b]
  · unfold wild; rw [h1]; simp only [h2, c, Bool.and_true, decide_eq_true_eq]; exact h4
  · unfold pieceTop; rw [ite_eq_right h4', h1]; exact d
/-- The instructions stand one behind the other, and their bytes are those that `ki-check` looks for. -/
theorem heap_bytes (t : W) {i : Nat} {M : Mach} {h : Cells} (H : heapAt i M h) : (heapOf t M h).1.fits 0 (heapOf t M h).2 = true ∧ ∃ f, ops[i - 4]? = some f ∧ f.code = (heapOf t M h).1.bytes := by
  obtain ⟨_, _, _, f, h1, h2⟩ := heap_facts H
  suffices G : (heapOf t M h).1.fits 0 (heapOf t M h).2 = true ∧ ((ops.find? (·.name = heapName M h)).map (·.code)) = some (heapOf t M h).1.bytes from ⟨G.1, f, h1, Option.some.inj (h2.symm.trans G.2)⟩
  cases M <;> cases h
  · exact Vec.boxTakeX_bytes t
  · exact Vec.boxGiveX_bytes t
  · exact Vec.arrNewX_bytes t
  · exact Vec.arrFillX_bytes
  · exact Vec.arrFreeX_bytes t
  · exact Vec.arrGrowX_bytes t
  · exact Vec.boxTakeA_bytes t
  · exact Vec.boxGiveA_bytes t
  · exact Vec.arrNewA_bytes t
  · exact Vec.arrFillA_bytes
  · exact Vec.arrFreeA_bytes t
  · exact Vec.arrGrowA_bytes t
  · exact Vec.boxTakeR_bytes
  · exact Vec.boxGiveR_bytes
  · exact Vec.arrNewR_bytes
  · exact Vec.arrFillR_bytes
  · exact Vec.arrFreeR_bytes
  · exact Vec.arrGrowR_bytes

variable {code : Nat → Option (Ins × Nat)} {k : Stack} {s t : State} {i nx : Nat}

/-- The machine is before a piece for boxes or arrays, and runs its instructions up to its end; it has not written in the stack in use (`still`): that is what `step` says of the piece, in some world. -/
theorem heap_follows {T : W} {M : Mach} {h : Cells} {u v : Vec.State} (hc : code s.pc = some (.piece i, nx)) (low : guard ≤ k.lim) (H : heapAt i M h)
    (a : Enter M (cells i) s u) (r : Ready T M h u) (g : Vec.Go (heapOf T M h).1 u v) (hv : v.pc = (heapOf T M h).2)
    (still : ∀ x : W, (s.r 4).toNat ≤ x.toNat → x.toNat < k.top → v.mem x = u.mem x)
    (z : Leave M (cells i) (heapOf T M h).2 nx v s t (s.mem.asked i (s.words i)).io) : Follows code k s t := by
  obtain ⟨j1, j2, j3, _⟩ := heap_facts H
  have ⟨e1, e2⟩ := heap_stops T M h
  obtain ⟨w, g', p⟩ := heap_runs T M h a.pc r
  have hw : (heapOf T M h).1.at w.pc = none := by rcases p with p | p; rw [p]; exact e2; rw [p.1]; exact e1
  obtain rfl := go_one g g' (by rw [hv]; exact e1) hw
  rcases p with p | p
  · exact absurd (hv.symm.trans p) (heap_end T M h)
  obtain ⟨f1, f2, f3, f4⟩ := M.facts
  refine piece_real hc low a z (fun _ => j1) ⟨p.2, ⟨false, ?_⟩, fun x _ h1 h2 => ?_⟩
  · unfold Right
    simp only [j1, Option.bind_none]
    exact ⟨_, (full_out _ i j3).symm⟩
  · have h2 := h2 j2
    rw [a.regs _ f1, f3] at h1
    exact still x (by omega) h2.2

/-! ### The whole machine -/

/-- What was done when the machine went from s to t: one instruction, as `step` says it (`Follows`; of a piece for which nothing is proved it is taken to be so), or all instructions of a piece. -/
inductive Runs (code : Nat → Option (Ins × Nat)) (k : Stack) (s t : State) : Prop
  | one : Follows code k s t → Runs code k s t
  | dot {M : Mach} {i nx : Nat} {j : Job} {u v : Vec.State} {l : Vec.Code} {e : Nat} : code s.pc = some (.piece i, nx) → jobOf i = some (M, j) → loopOf s.mem.io.fp M j = some (l, e) →
      Enter M (cells i) s u → Vec.Go l u v → v.pc = e → Leave M (cells i) e nx v s t (s.mem.asked i (s.words i)).io → Runs code k s t
  | print {M : Mach} {i nx : Nat} {j : Job} {u v : Vec.State} {l : Vec.Code} {o : Vec.Os} {e n N : Nat} {out : List (BitVec 8)} {b : Bool} : code s.pc = some (.piece i, nx) → jobOf i = some (M, j) →
      printOf M j = some (l, o, e, n) → Enter M (cells i) s u → Vec.Talks l o e N u out b v → Leave M (cells i) e nx v s t (s.mem.asked i (s.words i)).io → Runs code k s t
  | heap {M : Mach} {i nx : Nat} {h : Cells} {T : W} {u v : Vec.State} : code s.pc = some (.piece i, nx) → heapAt i M h → Enter M (cells i) s u → Ready T M h u → Vec.Go (heapOf T M h).1 u v →
      v.pc = (heapOf T M h).2 → (∀ x : W, (s.r 4).toNat ≤ x.toNat → x.toNat < k.top → v.mem x = u.mem x) → Leave M (cells i) (heapOf T M h).2 nx v s t (s.mem.asked i (s.words i)).io → Runs code k s t

theorem Runs.follows (low : guard ≤ k.lim) (h : Runs code k s t) : Follows code k s t := by
  cases h with
  | one h => exact h
  | dot hc hj hl a g hv z => exact dot_follows hc low hj hl a g hv z
  | print hc hj hl a D z => rcases print_follows hc low hj hl a D z with h | h; exact .inr h; exact h.1
  | heap hc H a r g hv still z => exact heap_follows hc low H a r g hv still z

/-- `code_right` for a machine that runs the instructions of the pieces: σ 0 is at the entry of a function, and each state comes from the one before by an instruction or by a whole piece, whatever the kernel
answers; or there the program stays or stops for good (Q). There is a world in which the source, run with it, comes to what the machine comes to. -/
theorem real_right {C : Ctx} (hC : checkCode C = true) {g : Nat} {d : Fun} (hd : C.prog[g]? = some d) {k : Stack} {vs : List W} {σ : Nat → State} {m : Mem}
    (h : Entry C.link k (C.entry g) d vs (σ 0) m) {Q : State → Prop} (run : ∀ n, Runs C.code k (σ n) (σ (n + 1)) ∨ Q (σ n)) :
    ∃ w : World, (∀ f, Returned C.code C.link k d ((σ 0).in w) (evalFun k C.prog f d vs (m.in w))) ∧ ∀ t, Go C.code k ((σ 0).in w) t → (∃ n, t = (σ n).in w) ∨ ∃ n, Q (σ n) :=
  run_right hC hd h fun n => (run n).imp (Runs.follows h.low) id

end Ki.Code
