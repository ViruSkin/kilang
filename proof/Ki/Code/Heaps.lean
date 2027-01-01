import Ki.Code.Real
import Ki.Code.HeapX86
import Ki.Code.HeapArm
import Ki.Code.HeapRv
import Ki.Code.GrowX86
import Ki.Code.GrowArm
import Ki.Code.GrowRv
import Ki.Code.Hold
/-!
The pieces for boxes and arrays, run instruction by instruction, keep the registers that `step` says they keep, come back to where it says, and write nothing in the stack (`heap_follows`), if they are given
what the program holds (`Vec.Asked`): what they write is in the cells and their record (`Vec.hold`), and these lie elsewhere.
And the main theorem for a machine that runs the instructions of the pieces: `real_right`.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Code

open Vec (Cells)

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

/-- The registers of what a piece is given (`Vec.effect`), and that of the thread on RISC-V (on the others it is no register that an instruction names). -/
def heapArgs : Mach → Cells → Nat × Nat × Nat
  | .x86, .take => (6, 7, 0) | .x86, .give => (3, 7, 0) | .x86, .new => (0, 3, 0) | .x86, .fill => (0, 6, 3) | .x86, .free => (0, 3, 0) | .x86, .grow => (3, 0, 6)
  | .arm, .take => (2, 3, 0) | .arm, .give => (1, 3, 0) | .arm, .new => (0, 1, 0) | .arm, .fill => (0, 2, 1) | .arm, .free => (0, 1, 0) | .arm, .grow => (1, 0, 2)
  | .rv, .take => (12, 13, 0) | .rv, .give => (11, 13, 0) | .rv, .new => (10, 11, 0) | .rv, .fill => (10, 12, 11) | .rv, .free => (10, 11, 0) | .rv, .grow => (11, 10, 12)
/-- What the piece does, by its registers. -/
def heapDoes (t : W) (M : Mach) (h : Cells) (u : Vec.State) : Option (W × Vec.Bytes) :=
  Vec.effect (M == .x86) t u.mem (u.r (heapArgs M h).1) (u.r (heapArgs M h).2.1) (u.r (heapArgs M h).2.2) h

theorem does_keeps {α} {c : Vec.Code} {s : Vec.State} {e : Nat} {o : Option α} {P : α → Vec.State → Prop} {L : List Nat} {M : Mach} {F : Vec.State → Prop} (d : Vec.Does c s e o P)
    (f : ∀ x u, o = some x → P x u → F u) (h : ∀ x u, P x u → Vec.Keeps L s u) (hL : (L.all fun q => !(M.has q && held (M.reg q))) = true) :
    ∃ v, Vec.Go c s v ∧ (v.pc = Vec.halted ∨ v.pc = e ∧ (∀ q, M.has q = true → held (M.reg q) = true → v.r q = s.r q) ∧ F v) := by
  obtain ⟨v, g, d⟩ := d
  cases o with
  | none => exact ⟨v, g, .inl d⟩
  | some x => exact ⟨v, g, .inr ⟨d.1, kept M (h x v d.2) hL, f x v rfl d.2⟩⟩
theorem reach_keeps {c : Vec.Code} {s : Vec.State} {e : Nat} {P : Vec.State → Prop} {L : List Nat} {M : Mach} {F : Vec.State → Prop} (d : Vec.Reach c s e P)
    (f : ∀ u, P u → F u) (h : ∀ u, P u → Vec.Keeps L s u) (hL : (L.all fun q => !(M.has q && held (M.reg q))) = true) :
    ∃ v, Vec.Go c s v ∧ (v.pc = Vec.halted ∨ v.pc = e ∧ (∀ q, M.has q = true → held (M.reg q) = true → v.r q = s.r q) ∧ F v) := by
  obtain ⟨v, g, pv, p⟩ := d
  exact ⟨v, g, .inr ⟨pv, kept M (h v p) hL, f v p⟩⟩

section
variable {t R : W} {lo hi : Nat} {free used : List Vec.Cell}

theorem heap_runs (M : Mach) (h : Cells) {u : Vec.State} (hp : u.pc = 0) (ht : M = .rv → u.r 4 = t) (H : Vec.Heap t R u.mem lo hi free used)
    (A : Vec.Asked t R lo hi used u.mem (u.r (heapArgs M h).1) (u.r (heapArgs M h).2.1) (u.r (heapArgs M h).2.2) h) :
    ∃ v, Vec.Go (heapOf t M h).1 u v ∧ (v.pc = Vec.halted ∨ v.pc = (heapOf t M h).2 ∧ (∀ q, M.has q = true → held (M.reg q) = true → v.r q = u.r q) ∧
      ∃ r, heapDoes t M h u = some (r, v.mem) ∧ (h = .take ∨ h = .new ∨ h = .grow → v.r M.ret = r)) := by
  have rm : (Vec.wd u.mem (t + 8)).toNat + 928 < 2 ^ 64 := by rw [H.found]; exact H.room.1
  have mid : ∀ p n s : W, Vec.Asked t R lo hi used u.mem p n s .grow → (Vec.wd u.mem (Vec.wd u.mem p)).ult n = true → ∀ y z, Vec.fit n s = some y → Vec.take t u.mem y.1 y.2 = some z →
      (Vec.wd (Vec.st8 (Vec.copyN z.2 z.1 (Vec.wd u.mem p) (Vec.wd u.mem (Vec.wd u.mem p) * s + 8).toNat) p z.1) (t + 8)).toNat + 928 < 2 ^ 64 := by
    rintro p n s ⟨hs, k, rest, q, hq, hk⟩ lt y z fy ft
    rw [Vec.grow_mid (H.perm q) hs hq hk lt fy ft]; exact H.room.1
  have some' : ∀ {o : Option (W × Vec.Bytes)} {x : W × Vec.Bytes} {m : Vec.Bytes}, o = some x → m = x.2 → o = some (x.1, m) := fun h1 h2 => by rw [h1, h2]
  cases M <;> cases h
  · exact does_keeps (Vec.box_take_x86 t u hp) (fun x v e p => ⟨x.1, some' e p.2.1, fun _ => p.1⟩) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.box_give_x86 t u hp) (fun v p => ⟨0, by rw [p.1]; rfl, by simp⟩) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_new_x86 t u hp) (fun x v e p => ⟨x.1, some' e p.2.1, fun _ => p.1⟩) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.arr_fill_x86 u hp) (fun v p => ⟨0, by rw [p.1]; rfl, by simp⟩) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_free_x86 t u hp) (fun x v e p => ⟨0, by rw [p.1]; exact congrArg (Option.map _) e, by simp⟩) (fun _ _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_grow_x86 t u hp) (fun x v e p => ⟨x.1, some' e p.2.1, fun _ => p.1⟩) (fun _ _ p => p.2.2) (by decide)
  · exact does_keeps (Vec.box_take_arm t u hp) (fun x v e p => ⟨x.1, some' e p.2.1, fun _ => p.1⟩) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.box_give_arm t u hp rm) (fun v p => ⟨0, by rw [p.1]; rfl, by simp⟩) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_new_arm t u hp) (fun x v e p => ⟨x.1, some' e p.2.1, fun _ => p.1⟩) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.arr_fill_arm u hp) (fun v p => ⟨0, by rw [p.1]; rfl, by simp⟩) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_free_arm t u hp rm) (fun x v e p => ⟨0, by rw [p.1]; exact congrArg (Option.map _) e, by simp⟩) (fun _ _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_grow_arm t u hp A.1 (mid _ _ _ A)) (fun x v e p => ⟨x.1, some' e p.2.1, fun _ => p.1⟩) (fun _ _ p => p.2.2) (by decide)
  all_goals obtain rfl := ht rfl
  · exact does_keeps (Vec.box_take_rv u hp) (fun x v e p => ⟨x.1, some' e p.2.1, fun _ => p.1⟩) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.box_give_rv u hp rm) (fun v p => ⟨0, by rw [p.1]; rfl, by simp⟩) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_new_rv u hp A) (fun x v e p => ⟨x.1, some' e p.2.1, fun _ => p.1⟩) (fun _ _ p => p.2.2) (by decide)
  · exact reach_keeps (Vec.arr_fill_rv u hp) (fun v p => ⟨0, by rw [p.1]; rfl, by simp⟩) (fun _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_free_rv u hp A.1 rm) (fun x v e p => ⟨0, by rw [p.1]; exact congrArg (Option.map _) e, by simp⟩) (fun _ _ p => p.2) (by decide)
  · exact does_keeps (Vec.arr_grow_rv u hp A.1 (mid _ _ _ A)) (fun x v e p => ⟨x.1, some' e p.2.1, fun _ => p.1⟩) (fun _ _ p => p.2.2) (by decide)
end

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

/-- The memory of the cells, their record and the word that leads to it lie apart from the stack. -/
structure Clear (k : Stack) (T R : W) (lo hi : Nat) : Prop where
  cells : hi ≤ k.lim ∨ k.top ≤ lo
  record : R.toNat + 928 ≤ k.lim ∨ k.top ≤ R.toNat + 128
  thread : T.toNat + 16 ≤ k.lim ∨ k.top ≤ T.toNat + 8

/-- What the program holds when it comes to a piece for boxes or arrays, and what it holds after it. The word that leads to an array that grows is a field in a cell or in a region: it is not on the stack. -/
structure Holds (k : Stack) (T R : W) (lo hi : Nat) (M : Mach) (h : Cells) (used used' : List Vec.Cell) (u v : Vec.State) : Prop where
  thread : M = .rv → u.r 4 = T
  asked : Vec.Asked T R lo hi used u.mem (u.r (heapArgs M h).1) (u.r (heapArgs M h).2.1) (u.r (heapArgs M h).2.2) h
  place : h = .grow → (u.r (heapArgs M h).1).toNat + 8 ≤ k.lim ∨ k.top ≤ (u.r (heapArgs M h).1).toNat
  moved : Vec.Moved u.mem v.mem (v.r M.ret) (u.r (heapArgs M h).1) (u.r (heapArgs M h).2.1) (u.r (heapArgs M h).2.2) used used' h

section
variable {T R : W} {lo hi : Nat} {free used used' : List Vec.Cell}

/-- The machine is before a piece for boxes or arrays, whose record is in order, and runs its instructions up to its end. It has written nothing in the stack: that is what `step` says of the piece, in some world.
And the record is in order after it. -/
theorem heap_follows {M : Mach} {h : Cells} {u v : Vec.State} (hc : code s.pc = some (.piece i, nx)) (low : guard ≤ k.lim) (H : heapAt i M h) (C : Clear k T R lo hi)
    (P : Vec.Heap T R s.mem lo hi free used) (a : Enter M (cells i) s u) (r : Holds k T R lo hi M h used used' u v) (g : Vec.Go (heapOf T M h).1 u v) (hv : v.pc = (heapOf T M h).2)
    (z : Leave M (cells i) (heapOf T M h).2 nx v s t (s.mem.asked i (s.words i)).io) : Follows code k s t ∧ ∃ free', Vec.Heap T R t.mem lo hi free' used' := by
  obtain ⟨j1, j2, j3, _⟩ := heap_facts H
  have hcell : cells i = false := by unfold cells; rw [j1]
  have mu : u.mem = s.mem.byte := funext fun x => a.mem x (by rw [hcell]; rfl)
  have mt : t.mem.byte = v.mem := funext fun x => z.mem x (by rw [hcell]; rfl)
  rw [← mu] at P
  have ⟨e1, e2⟩ := heap_stops T M h
  obtain ⟨w, g', p⟩ := heap_runs M h a.pc r.thread P r.asked
  have hw : (heapOf T M h).1.at w.pc = none := by rcases p with p | p; rw [p]; exact e2; rw [p.1]; exact e1
  obtain rfl := go_one g g' (by rw [hv]; exact e1) hw
  rcases p with p | ⟨_, p, x, d, ans⟩
  · exact absurd (hv.symm.trans p) (heap_end T M h)
  have mv : Vec.Moved u.mem v.mem x (u.r (heapArgs M h).1) (u.r (heapArgs M h).2.1) (u.r (heapArgs M h).2.2) used used' h := by
    have := r.moved
    cases h with
    | take => rw [ans (by simp)] at this; exact this
    | new => rw [ans (by simp)] at this; exact this
    | give => exact this
    | free => exact this
    | fill => exact this
    | grow => exact this
  obtain ⟨P', far⟩ := Vec.hold P r.asked d mv
  rw [mt]
  refine ⟨piece_real hc low a z (wild_late j2) (fun _ => j1) ⟨p, ⟨false, ?_⟩, fun x _ h1 h2 => ?_⟩, P'⟩
  · unfold Right
    simp only [j1, Option.bind_none]
    exact ⟨_, (full_out _ i j3).symm⟩
  · have h2 := h2 j2
    have c1 := C.cells; have c2 := C.record
    rw [no_made j1, ← mu]
    exact far x (by omega) (by omega) fun e => by have := r.place e; omega

/-! ### The whole machine -/

/-- Nothing is written where the program has nothing to write: in the record of the cells, and in the memory of the cells but for those in use. -/
def Tidy (T R : W) (lo hi : Nat) (used : List Vec.Cell) (s t : State) : Prop :=
  ∀ x : W, (∀ c ∈ used, ¬ c.has x) → (lo ≤ x.toNat ∧ x.toNat < hi ∨ R.toNat + 128 ≤ x.toNat ∧ x.toNat < R.toNat + 928 ∨ T.toNat + 8 ≤ x.toNat ∧ x.toNat < T.toNat + 16) → t.mem x = s.mem x

/-- What was done when the machine went from s to t: one instruction, as `step` says it (`Follows`; of a piece for which nothing is proved it is taken to be so), or all instructions of a piece.
`used` and `used'` are the cells in use before and after. -/
inductive Runs (code : Nat → Option (Ins × Nat)) (k : Stack) (T R : W) (lo hi : Nat) (used used' : List Vec.Cell) (s t : State) : Prop
  | one : Follows code k s t → Tidy T R lo hi used s t → used' = used → Runs code k T R lo hi used used' s t
  | dot {M : Mach} {i nx : Nat} {j : Job} {u v : Vec.State} {l : Vec.Code} {e : Nat} : code s.pc = some (.piece i, nx) → jobOf i = some (M, j) → loopOf s.mem.io.fp M j = some (l, e) →
      Enter M (cells i) s u → Vec.Go l u v → v.pc = e → Leave M (cells i) e nx v s t (s.mem.asked i (s.words i)).io → used' = used → Runs code k T R lo hi used used' s t
  /-- What `axpby`, `vaxpby` and `copy` change is an array of the program: it lies in none of the places of `Tidy`. -/
  | move {M : Mach} {i nx : Nat} {j : Job} {u v : Vec.State} {l : Vec.Code} {e : Nat} : code s.pc = some (.piece i, nx) → jobOf i = some (M, j) → moveOf s.mem.io.fp M j = some (l, e) → Enter M (cells i) s u → Vec.Go l u v →
      v.pc = e → Leave M (cells i) e nx v s t (s.mem.asked i (s.words i)).io → Tidy T R lo hi used s t → used' = used → Runs code k T R lo hi used used' s t
  | print {M : Mach} {i nx : Nat} {j : Job} {u v : Vec.State} {l : Vec.Code} {o : Vec.Os} {e n N : Nat} {out : List (BitVec 8)} {b : Bool} : code s.pc = some (.piece i, nx) → jobOf i = some (M, j) →
      printOf M j = some (l, o, e, n) → Enter M (cells i) s u → Vec.Talks l o e N u out b v → Leave M (cells i) e nx v s t (s.mem.asked i (s.words i)).io → used' = used → Runs code k T R lo hi used used' s t
  | heap {M : Mach} {i nx : Nat} {h : Cells} {u v : Vec.State} : code s.pc = some (.piece i, nx) → heapAt i M h → Enter M (cells i) s u → Holds k T R lo hi M h used used' u v → Vec.Go (heapOf T M h).1 u v →
      v.pc = (heapOf T M h).2 → Leave M (cells i) (heapOf T M h).2 nx v s t (s.mem.asked i (s.words i)).io → Runs code k T R lo hi used used' s t

/-- A piece that is none of `wilds`, and changes no array, writes only in the stack that is not in use. -/
theorem piece_tidy {j} (hc : code s.pc = some (.piece i, nx)) (hj : jobOf i = some j) (hw : wild i = false) (hn : ∀ m : Mem, ∀ as, m.made i as = m.byte) (C : Clear k T R lo hi) (h : Follows code k s t) : Tidy T R lo hi used s t ∨ Ends code k s := by
  rcases h with ⟨w, h⟩ | h
  · left
    intro x _ hx
    unfold step at h
    simp only [show (s.in w).pc = s.pc from rfl, hc, in_r] at h
    by_cases h1 : (s.r 4).toNat < k.lim + 256
    · exact Out.noConfusion ((ite_eq_left h1).symm.trans h)
    by_cases h2 : k.top < (s.r 4).toNat ∨ k.calm i s.mem (s.words i) = false
    · exact Out.noConfusion ((ite_eq_left h2).symm.trans ((ite_eq_right h1).symm.trans h))
    replace h := (ite_eq_right h2).symm.trans ((ite_eq_right h1).symm.trans h)
    have e := congrArg (fun o : Out => match o with | .next s => s.mem.byte x | _ => 0) h
    simp only at e
    have c1 := C.cells; have c2 := C.record; have c3 := C.thread
    have n1 : ¬ (k.lim ≤ x.toNat ∧ x.toNat < (s.r 4).toNat) := by omega
    replace e := (ite_eq_right n1).symm.trans e
    unfold Mem.after at e
    rw [ite_eq_right (show ¬ wild i = true by simp [hw])] at e
    exact (e.symm.trans (congrFun (hn _ _) x))
  · exact .inr h

theorem Runs.follows (low : guard ≤ k.lim) (C : Clear k T R lo hi) (P : Vec.Heap T R s.mem lo hi free used) (h : Runs code k T R lo hi used used' s t) :
    Follows code k s t ∧ ((∃ free', Vec.Heap T R t.mem lo hi free' used') ∨ Ends code k s) := by
  cases h with
  | one h d e => subst e; exact ⟨h, .inl ⟨_, P.write d⟩⟩
  | dot hc hj hl a g hv z e =>
    subst e
    have h := dot_follows hc low hj hl a g hv z
    exact ⟨h, (piece_tidy hc hj (job_facts hj).2.2.2 (fun _ _ => loop_made hj hl _ _) C h).imp (fun d => ⟨_, P.write d⟩) id⟩
  | move hc hj hl a g hv z d e => subst e; exact ⟨move_follows hc low hj hl a g hv z, .inl ⟨_, P.write d⟩⟩
  | print hc hj hl a D z e =>
    subst e
    have h : Follows code k s t := by rcases print_follows hc low hj hl a D z with h | h; exact .inr h; exact h.1
    exact ⟨h, (piece_tidy hc hj (job_facts hj).2.2.2 (fun _ _ => print_made hj hl _ _) C h).imp (fun d => ⟨_, P.write d⟩) id⟩
  | heap hc H a r g hv z => have h := heap_follows hc low H C P a r g hv z; exact ⟨h.1, .inl h.2⟩
end

open Classical in
/-- `code_right` for a machine that runs the instructions of the pieces: σ 0 is at the entry of a function, and each state comes from the one before by an instruction or by a whole piece, whatever the kernel
answers; or there the program stays or stops for good (Q). used n are the cells in use at σ n; the record of the cells is in order at the start (`Vec.Heap.start`: it is empty). There is a world in which the source,
run with it, comes to what the machine comes to. -/
theorem real_right {C : Ctx} (hC : checkCode C = true) {g : Nat} {d : Fun} (hd : C.prog[g]? = some d) {k : Stack} {vs : List W} {σ : Nat → State} {m : Mem}
    (h : Entry C.link k (C.entry g) d vs (σ 0) m) {T R : W} {lo hi : Nat} {free : List Vec.Cell} {used : Nat → List Vec.Cell} (clear : Clear k T R lo hi) (start : Vec.Heap T R (σ 0).mem lo hi free (used 0))
    {Q : State → Prop} (run : ∀ n, Runs C.code k T R lo hi (used n) (used (n + 1)) (σ n) (σ (n + 1)) ∨ Q (σ n)) :
    ∃ w : World, (∀ f, Returned C.code C.link k d ((σ 0).in w) (evalFun k C.prog f d vs (m.in w))) ∧ ∀ t, Go C.code k ((σ 0).in w) t → (∃ n, t = (σ n).in w) ∨ ∃ n, Q (σ n) := by
  -- the run as far as it goes: it stays where the program stops
  let at' : Nat → Nat := fun n => Nat.rec 0 (fun _ i => if Q (σ i) ∨ Ends C.code k (σ i) then i else i + 1) n
  have next : ∀ n, at' (n + 1) = if Q (σ (at' n)) ∨ Ends C.code k (σ (at' n)) then at' n else at' n + 1 := fun n => rfl
  have inv : ∀ n, ∃ free', Vec.Heap T R (σ (at' n)).mem lo hi free' (used (at' n)) := by
    intro n
    induction n with
    | zero => exact ⟨free, start⟩
    | succ n ih =>
      obtain ⟨f, P⟩ := ih
      rw [next]
      split
      · exact ⟨f, P⟩
      · rename_i q
        simp only [not_or] at q
        exact (((run (at' n)).resolve_right q.1).follows h.low clear P).2.resolve_right q.2
  obtain ⟨w, h1, h2⟩ := run_right hC hd (σ := fun n => σ (at' n)) h (Q := Q) fun n => by
    simp only [next]
    split
    · rename_i q; exact q.symm.imp .inr id
    · rename_i q
      simp only [not_or] at q
      obtain ⟨f, P⟩ := inv n
      exact .inl (((run (at' n)).resolve_right q.1).follows h.low clear P).1
  exact ⟨w, h1, fun t g => (h2 t g).imp (fun ⟨n, e⟩ => ⟨_, e⟩) fun ⟨n, q⟩ => ⟨_, q⟩⟩

end Ki.Code
