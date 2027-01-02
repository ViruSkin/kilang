import Ki.Code.Worlds
import Ki.Code.Arm
import Ki.Code.Rv
/-!
What a run of a piece must be for `step` to tell it (`piece_goes`): the registers that it must keep it keeps, it changes no memory but below the stack pointer (or, if it is one of `wilds`,
outside of the stack; or as `Mem.made` says, for `axpby`), and its answer is the sum that `Job.sum` says, if it has one. And the way from the registers of a machine, as `Vec.lean` counts them, to those of `X86.lean`.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Code

/-- The words that piece i is given. -/
def State.words (s : State) (i : Nat) : List W := (pieceRegs i).map s.r

/-- The answer v is right for piece i, if the processor turns 16 bits as b says. -/
def Right (i : Nat) (m : Mem) (as : List W) (b : Bool) (v : W) : Prop :=
  match (jobOf i).bind fun j => j.2.sum m.io.fp b m j.1 as with | some w => v = pieceOut i w | none => ∃ w, v = pieceOut i w

theorem no_made {i : Nat} (h : jobOf i = none) (m : Mem) (as : List W) : m.made i as = m.byte := by unfold Mem.made; rw [h]
/-- The loops that use `cell` change nothing that is told. -/
theorem cells_made {i : Nat} (h : cells i = true) (m : Mem) (as : List W) : m.made i as = m.byte := by
  unfold cells at h; unfold Mem.made
  cases e : jobOf i with
  | none => rfl
  | some p =>
    obtain ⟨M, j⟩ := p
    rw [e] at h
    cases j <;> first | rfl | (cases M <;> cases h)

theorem piece_goes {code : Nat → Option (Ins × Nat)} {k : Stack} {s t : State} {i nx : Nat} {b : Bool} (hc : code s.pc = some (.piece i, nx)) (low : guard ≤ k.lim)
    (hpc : t.pc = nx) (hfl : t.fl = none) (hr : ∀ x, keeps i x = true → t.r x = s.r x) (hv : Right i s.mem (s.words i) b (t.r 0)) (hw : wild i = true → (jobOf i) = none)
    (hm : ∀ x : W, ¬ (k.lim ≤ x.toNat ∧ x.toNat < (s.r 4).toNat) → (wild i = true → k.lim ≤ x.toNat ∧ x.toNat < k.top) → t.mem x = s.mem.made i (s.words i) x)
    (hio : t.mem.io = (s.mem.asked i (s.words i)).io) : Follows code k s t := by
  by_cases h1 : (s.r 4).toNat < k.lim + 256
  · right; intro w u h
    unfold step at h
    simp only [show (s.in w).pc = s.pc from rfl, hc, in_r] at h
    exact Out.noConfusion ((ite_eq_left h1).symm.trans h)
  by_cases h2 : k.top < (s.r 4).toNat ∨ k.calm i s.mem (s.words i) = false
  · right; intro w u h
    unfold step at h
    simp only [show (s.in w).pc = s.pc from rfl, hc, in_r] at h
    exact Out.noConfusion ((ite_eq_left h2).symm.trans ((ite_eq_right h1).symm.trans h))
  left
  obtain ⟨v, ev⟩ : ∃ v, t.r 0 = pieceOut i (match (jobOf i).bind fun j => j.2.sum s.mem.io.fp b s.mem j.1 (s.words i) with | some w => w | none => v) := by
    unfold Right at hv
    split at hv
    · rename_i w e; exact ⟨0, by rw [hv]⟩
    · obtain ⟨w, e⟩ := hv; exact ⟨w, e⟩
  let w : World := ⟨fun _ => (v, fun j => if wild i then t.mem (BitVec.ofNat 64 j) else if b then 1 else 0),
    fun _ x => if h : x.toNat < 33 then t.r ⟨x.toNat, h⟩ else (t.mem x).setWidth 64⟩
  refine ⟨w, ?_⟩
  unfold step
  simp only [show (s.in w).pc = s.pc from rfl, hc, in_r]
  refine (ite_eq_right h1).trans ((ite_eq_right h2).trans ?_)
  have hg : ((s.in w).mem.asked i ((pieceRegs i).map s.r)).gives i ((pieceRegs i).map s.r) =
      match (jobOf i).bind fun j => j.2.sum s.mem.io.fp b s.mem j.1 (s.words i) with | some w => w | none => v := by
    unfold Mem.gives
    show (match (jobOf i).bind fun j => j.2.sum s.mem.io.fp ((if wild i then t.mem (BitVec.ofNat 64 0) else if b then 1 else 0) != 0) s.mem j.1 (s.words i) with | some w => w | none => v) = _
    by_cases hwi : wild i = true
    · rw [hw hwi]; rfl
    · rw [ite_eq_right hwi, show ((if b then (1 : BitVec 8) else 0) != 0) = b by cases b <;> decide]
  obtain ⟨pc, r, fl, mem⟩ := t
  simp only at hpc hfl hr hm hio ev
  subst hpc; subst hfl
  refine congrArg Out.next ?_
  simp only [State.in, State.mk.injEq, true_and]
  refine ⟨funext fun x => ?_, Mem.ext' (fun x => ?_) (by simp only [Mem.in, hio]; rfl)⟩
  · by_cases h0 : x = 0
    · subst h0; rw [ite_eq_left rfl, ev]; exact congrArg _ hg
    rw [ite_eq_right h0]
    by_cases hx : keeps i x = true
    · rw [ite_eq_left hx]; exact (hr x hx).symm
    rw [ite_eq_right hx]
    have e : (BitVec.ofNat 64 x.val).toNat = x.val := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
    show (if h : (BitVec.ofNat 64 x.val).toNat < 33 then r ⟨_, h⟩ else _) = r x
    rw [dite_eq_left (by rw [e]; exact x.isLt)]
    exact congrArg r (Fin.ext e)
  · show (if _ then _ else _) = mem x
    by_cases hx : k.lim ≤ x.toNat ∧ x.toNat < (s.r 4).toNat
    · refine (ite_eq_left hx).trans ?_
      show BitVec.setWidth 8 (if h : x.toNat < 33 then r ⟨_, h⟩ else (mem x).setWidth 64) = mem x
      rw [dite_eq_right (by unfold guard at low; omega)]; simp
    refine (ite_eq_right hx).trans ?_
    unfold Mem.after
    by_cases hwi : wild i = true
    · rw [ite_eq_left hwi]
      show (if _ then _ else _) = mem x
      by_cases hs : k.lim ≤ x.toNat ∧ x.toNat < k.top
      · rw [ite_eq_left hs]; exact ((hm x hx fun _ => hs).trans (congrFun (no_made (hw hwi) s.mem (s.words i)) x)).symm
      · rw [ite_eq_right hs]
        show (if wild i then mem (BitVec.ofNat 64 x.toNat) else _) = mem x
        rw [ite_eq_left hwi]; simp
    · rw [ite_eq_right hwi]; exact (hm x hx fun h => absurd h hwi).symm

/-! ### The registers of the machines -/

/-- Register q of a machine, as `X86.lean` (`Arm.lean`, `Rv.lean`) has it; and which there are: on RISC-V x0 is none, x3 and x4 no program has. -/
def Mach.reg : Mach → Nat → Reg
  | .x86, q => if h : q < 16 then ⟨q, by omega⟩ else 32
  | .arm, q => Arm.xs q
  | .rv, q => Rv.x q
def Mach.has : Mach → Nat → Bool
  | .x86, q => q < 16
  | .arm, q => q < 32
  | .rv, q => q < 32 && q != 0 && q != 3 && q != 4
/-- The stack pointer and the register of the answer. -/
def Mach.sp : Mach → Nat | .x86 => 4 | .arm => 31 | .rv => 2
def Mach.ret : Mach → Nat | .x86 => 0 | .arm => 0 | .rv => 10

/-- The machine at the first byte of a piece, as `Vec.lean` tells it: the same registers and the same memory, but, if the piece uses them (c), for the 4 bytes that are no memory of the program (`cell`); in its vector
registers and its flags is whatever there is. -/
structure Enter (M : Mach) (c : Bool) (s : State) (u : Vec.State) : Prop where
  pc : u.pc = 0
  regs : ∀ q, M.has q = true → u.r q = s.r (M.reg q)
  mem : ∀ x, (c && cell x) = false → u.mem x = s.mem x
/-- The same behind its last byte, e. What the program did before and what it was told (`io`) is not a thing of the machine. -/
structure Leave (M : Mach) (c : Bool) (e nx : Nat) (u : Vec.State) (s t : State) (io : Io) : Prop where
  pc : u.pc = e ∧ t.pc = nx
  fl : t.fl = none
  regs : ∀ q, M.has q = true → t.r (M.reg q) = u.r q
  /-- registers that the machine does not have -/
  none : ∀ x, held x = true → (∀ q, M.has q = true → M.reg q ≠ x) → t.r x = s.r x
  mem : ∀ x, (c && cell x) = false → t.mem x = u.mem x
  cell : ∀ x, (c && cell x) = true → t.mem x = s.mem x
  io : t.mem.io = io

/-- What must be known of a run of piece i from u to v: M is its machine. -/
structure Fine (M : Mach) (i : Nat) (k : Stack) (m : Mem) (as : List W) (u v : Vec.State) : Prop where
  held : ∀ q, M.has q = true → held (M.reg q) = true → v.r q = u.r q
  ans : ∃ b, Right i m as b (v.r M.ret)
  mem : ∀ x : W, (cells i && cell x) = false → ¬ (k.lim ≤ x.toNat ∧ x.toNat < (u.r M.sp).toNat) → (wild i = true → k.lim ≤ x.toNat ∧ x.toNat < k.top) → v.mem x = m.made i as x

/-- No piece whose work is told (`jobOf`) is one of those that leave r8 to r11, and what a piece leaves is `held` then. -/
theorem job_late {i : Nat} {x} (h : jobOf i = some x) : ¬ i < 77 := fun g => by
  have : ∀ i < 77, (jobOf i).isNone = true := by decide
  have := this i g; rw [h] at this; cases this
theorem wild_late {i : Nat} (h : wild i = true) : ¬ i < 77 := fun g => by
  have : ∀ i < 77, wild i = false := by decide
  have := this i g; rw [h] at this; cases this
theorem keeps_late {i : Nat} (h : ¬ i < 77) (x : Reg) : keeps i x = held x := by simp [keeps, h]

theorem Mach.facts (M : Mach) : M.has M.sp = true ∧ M.has M.ret = true ∧ M.reg M.sp = 4 ∧ M.reg M.ret = 0 := by cases M <;> decide

theorem piece_real {code : Nat → Option (Ins × Nat)} {k : Stack} {M : Mach} {s t : State} {u v : Vec.State} {i nx e : Nat} (hc : code s.pc = some (.piece i, nx)) (low : guard ≤ k.lim)
    (a : Enter M (cells i) s u) (z : Leave M (cells i) e nx v s t (s.mem.asked i (s.words i)).io) (hi : ¬ i < 77) (hw : wild i = true → (jobOf i) = none) (f : Fine M i k s.mem (s.words i) u v) : Follows code k s t := by
  obtain ⟨f1, f2, f3, f4⟩ := M.facts
  obtain ⟨b, hb⟩ := f.ans
  refine piece_goes (b := b) hc low z.pc.2 z.fl (fun x hx => ?_) (by rw [← f4, z.regs _ f2]; exact hb) hw (fun x h1 h2 => ?_) z.io
  · rw [keeps_late hi] at hx
    by_cases h : ∃ q, M.has q = true ∧ M.reg q = x
    · obtain ⟨q, h1, h2⟩ := h
      subst h2
      rw [z.regs q h1, f.held q h1 hx, a.regs q h1]
    · exact z.none x hx fun q h1 h2 => h ⟨q, h1, h2⟩
  · cases hx : (cells i && Ki.Code.cell x)
    · rw [z.mem x hx, f.mem x hx (by rw [a.regs _ f1, f3]; exact h1) h2]
    · rw [cells_made (by simp only [Bool.and_eq_true] at hx; exact hx.1)]; exact z.cell x hx

end Ki.Code
