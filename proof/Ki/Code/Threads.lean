import Ki.Code.X86
import Ki.Code.Same
/-!
Two threads at the same time, as `(par a b)` has them. Each has its own registers, its own stack and its own talk with the system (`Io`: also where its
words lie); the memory they share. An instruction of one, then one or more of the other, in any order that comes: `both` runs them after a list
that says whose turn it is. `reads` and `writes` say what bytes an instruction looks at and changes; that `step` keeps to them is proved here.

`Ki.Code.par_any`: if neither writes what the other reads or writes, all orders end the same, and so as if a ran first and then b, which is what
`code_right` speaks of. That a and b of a program are so is what the types of Ki are for.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Code.Threads

/-! ### Steps that keep to their bytes -/

/-- Something that runs beside others: T is what it has for itself. -/
structure Runner (T : Type) where
  step : T → (W → BitVec 8) → T × (W → BitVec 8)
  reads : T → (W → BitVec 8) → W → Prop
  writes : T → W → Prop
  /-- What it does not say it writes stays. -/
  frame : ∀ t m x, ¬ writes t x → (step t m).2 x = m x
  /-- What it does depends on nothing but what it says it reads; of what it may write it may leave a part as it was. -/
  only : ∀ t m n, (∀ x, reads t m x → m x = n x) → (step t m).1 = (step t n).1 ∧
    ∀ x, writes t x → (step t m).2 x = (step t n).2 x ∨ (step t m).2 x = m x ∧ (step t n).2 x = n x

variable {T U : Type}

/-- n steps of one that is alone. -/
def Runner.alone (A : Runner T) : Nat → T → (W → BitVec 8) → T × (W → BitVec 8)
  | 0, t, m => (t, m)
  | n + 1, t, m => let (t, m) := A.alone n t m; A.step t m

/-- Does it write (read) the byte x in the first n steps, if it is alone? -/
def Runner.wrote (A : Runner T) (n : Nat) (t : T) (m : W → BitVec 8) (x : W) : Prop := ∃ i < n, A.writes (A.alone i t m).1 x
def Runner.read (A : Runner T) (n : Nat) (t : T) (m : W → BitVec 8) (x : W) : Prop := ∃ i < n, A.reads (A.alone i t m).1 (A.alone i t m).2 x

/-- Both, in the order of the list: true is a step of the first. -/
def both (A : Runner T) (B : Runner U) : List Bool → T → U → (W → BitVec 8) → T × U × (W → BitVec 8)
  | [], t, u, m => (t, u, m)
  | true :: l, t, u, m => let (t, m) := A.step t m; both A B l t u m
  | false :: l, t, u, m => let (u, m) := B.step u m; both A B l t u m

/-- Neither writes what the other reads or writes, in so many steps of each. -/
def Apart (A : Runner T) (B : Runner U) (p q : Nat) (t : T) (u : U) (m : W → BitVec 8) : Prop :=
  (∀ x, A.wrote p t m x → ¬ B.read q u m x ∧ ¬ B.wrote q u m x) ∧ ∀ x, B.wrote q u m x → ¬ A.read p t m x

theorem Runner.same (A : Runner T) (t : T) (m : W → BitVec 8) (x : W) : ∀ n, ¬ A.wrote n t m x → (A.alone n t m).2 x = m x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have h1 : ¬ A.writes (A.alone n t m).1 x := fun hw => h ⟨n, by omega, hw⟩
    have h2 : ¬ A.wrote n t m x := fun ⟨i, hi, hw⟩ => h ⟨i, by omega, hw⟩
    show (A.step (A.alone n t m).1 (A.alone n t m).2).2 x = m x
    rw [A.frame _ _ _ h1, ih h2]

open Classical in
/-- The memory after i steps of A and j of B: what A wrote is as A alone has it, all else as B alone has it. -/
noncomputable def merge (A : Runner T) (B : Runner U) (t : T) (u : U) (m : W → BitVec 8) (i j : Nat) : W → BitVec 8 :=
  fun x => if A.wrote i t m x then (A.alone i t m).2 x else (B.alone j u m).2 x

theorem merge_a {A : Runner T} {B : Runner U} {t : T} {u : U} {m : W → BitVec 8} {p q i j : Nat} (h : Apart A B p q t u m) (hi : i < p) (hj : j ≤ q) :
    A.step (A.alone i t m).1 (merge A B t u m i j) = ((A.alone (i + 1) t m).1, merge A B t u m (i + 1) j) := by
  have agree : ∀ x, A.reads (A.alone i t m).1 (A.alone i t m).2 x → (A.alone i t m).2 x = merge A B t u m i j x := by
    intro x hx
    unfold merge
    split
    · rfl
    · rename_i hn
      rw [A.same _ _ _ _ hn, B.same]
      exact fun ⟨k, hk, hw⟩ => h.2 x ⟨k, by omega, hw⟩ ⟨i, hi, hx⟩
  obtain ⟨h1, h2⟩ := A.only _ _ _ agree
  refine Prod.ext h1.symm (funext fun x => ?_)
  by_cases hw : A.writes (A.alone i t m).1 x
  · have h3 : A.wrote (i + 1) t m x := ⟨i, by omega, hw⟩
    rcases h2 x hw with h2 | ⟨h2, h4⟩
    · rw [← h2]
      simp only [merge, h3, ite_true]; rfl
    · have e : (A.alone (i + 1) t m).2 x = (A.alone i t m).2 x := h2
      rw [h4]
      simp only [merge, h3, ite_true, e]
      split
      · rfl
      · rename_i hn
        rw [A.same _ _ _ _ hn, B.same]
        exact fun ⟨k, hk, hx⟩ => (h.1 x ⟨i, hi, hw⟩).2 ⟨k, by omega, hx⟩
  · rw [A.frame _ _ _ hw]
    have e : A.wrote (i + 1) t m x ↔ A.wrote i t m x :=
      ⟨fun ⟨k, hk, hx⟩ => by
        by_cases hki : k = i
        · subst hki; exact absurd hx hw
        · exact ⟨k, by omega, hx⟩, fun ⟨k, hk, hx⟩ => ⟨k, by omega, hx⟩⟩
    have e2 : (A.alone (i + 1) t m).2 x = (A.alone i t m).2 x := A.frame _ _ _ hw
    simp only [merge, e2]
    split <;> rename_i h1 <;> split <;> rename_i h2 <;> first | rfl | exact absurd (e.2 h1) h2 | exact absurd (e.1 h2) h1

theorem merge_b {A : Runner T} {B : Runner U} {t : T} {u : U} {m : W → BitVec 8} {p q i j : Nat} (h : Apart A B p q t u m) (hi : i ≤ p) (hj : j < q) :
    B.step (B.alone j u m).1 (merge A B t u m i j) = ((B.alone (j + 1) u m).1, merge A B t u m i (j + 1)) := by
  have agree : ∀ x, B.reads (B.alone j u m).1 (B.alone j u m).2 x → (B.alone j u m).2 x = merge A B t u m i j x := by
    intro x hx
    have : ¬ A.wrote i t m x := fun ⟨k, hk, hw⟩ => (h.1 x ⟨k, by omega, hw⟩).1 ⟨j, hj, hx⟩
    simp only [merge, this, ite_false]
  obtain ⟨h1, h2⟩ := B.only _ _ _ agree
  refine Prod.ext h1.symm (funext fun x => ?_)
  by_cases hw : B.writes (B.alone j u m).1 x
  · have : ¬ A.wrote i t m x := fun ⟨k, hk, hx⟩ => (h.1 x ⟨k, by omega, hx⟩).2 ⟨j, hj, hw⟩
    rcases h2 x hw with h2 | ⟨h2, h4⟩
    · rw [← h2]
      simp only [merge, this, ite_false]; rfl
    · have e : (B.alone (j + 1) u m).2 x = (B.alone j u m).2 x := h2
      rw [h4]
      simp only [merge, this, ite_false, e]
  · rw [B.frame _ _ _ hw]
    have e2 : (B.alone (j + 1) u m).2 x = (B.alone j u m).2 x := B.frame _ _ _ hw
    simp only [merge, e2]

theorem both_from {A : Runner T} {B : Runner U} {t : T} {u : U} {m : W → BitVec 8} {p q : Nat} (h : Apart A B p q t u m) :
    ∀ (l : List Bool) (i j : Nat), i + l.count true ≤ p → j + l.count false ≤ q →
      both A B l (A.alone i t m).1 (B.alone j u m).1 (merge A B t u m i j) =
        ((A.alone (i + l.count true) t m).1, (B.alone (j + l.count false) u m).1, merge A B t u m (i + l.count true) (j + l.count false)) := by
  intro l
  induction l with
  | nil => intro i j _ _; rfl
  | cons b l ih =>
    intro i j hi hj
    cases b with
    | true =>
      simp only [List.count_cons_self, List.count_cons_of_ne (show true ≠ false by decide)] at hi hj ⊢
      simp only [both, merge_a h (show i < p by omega) (show j ≤ q by omega)]
      rw [ih (i + 1) j (by omega) hj, show i + 1 + l.count true = i + (l.count true + 1) by omega]
    | false =>
      simp only [List.count_cons_self, List.count_cons_of_ne (show false ≠ true by decide)] at hi hj ⊢
      simp only [both, merge_b h (show i ≤ p by omega) (show j < q by omega)]
      rw [ih i (j + 1) hi (by omega), show j + 1 + l.count false = j + (l.count false + 1) by omega]

/-- Whatever the order in which the steps of the two come, p of the first and q of the second, they end as if the first had run before the second. -/
theorem any_order {A : Runner T} {B : Runner U} {t : T} {u : U} {m : W → BitVec 8} {p q : Nat} (h : Apart A B p q t u m) (l : List Bool)
    (hp : l.count true = p) (hq : l.count false = q) :
    both A B l t u m = ((A.alone p t m).1, B.alone q u (A.alone p t m).2) := by
  have base : merge A B t u m 0 0 = m := by
    funext x
    have : ¬ A.wrote 0 t m x := fun ⟨_, hk, _⟩ => by omega
    simp only [merge, this, ite_false]; rfl
  have all : ∀ l : List Bool, l.count true = p → l.count false = q → both A B l t u m = ((A.alone p t m).1, (B.alone q u m).1, merge A B t u m p q) := by
    intro l hp hq
    have := both_from h l 0 0 (by omega) (by omega)
    rw [base, Nat.zero_add, Nat.zero_add, hp, hq] at this
    exact this
  -- the one after the other is one of the orders
  have run : ∀ (n : Nat) (l : List Bool) (t : T) (u : U) (m : W → BitVec 8),
      both A B (List.replicate n true ++ l) t u m = both A B l (A.alone n t m).1 u (A.alone n t m).2 := by
    intro n
    induction n with
    | zero => intro l t u m; rfl
    | succ n ih => intro l t u m; rw [List.replicate_succ', List.append_assoc, ih]; rfl
  have run' : ∀ (n : Nat) (t : T) (u : U) (m : W → BitVec 8), both A B (List.replicate n false) t u m = (t, B.alone n u m) := by
    intro n
    have : ∀ (n : Nat) (l : List Bool) (t : T) (u : U) (m : W → BitVec 8),
        both A B (List.replicate n false ++ l) t u m = both A B l t (B.alone n u m).1 (B.alone n u m).2 := by
      intro n
      induction n with
      | zero => intro l t u m; rfl
      | succ n ih => intro l t u m; rw [List.replicate_succ', List.append_assoc, ih]; rfl
    intro t u m
    have := this n [] t u m
    rw [List.append_nil] at this; rw [this]; rfl
  have seq := all (List.replicate p true ++ List.replicate q false) (by simp [List.count_replicate]) (by simp [List.count_replicate])
  rw [run, run'] at seq
  rw [all l hp hq, ← seq]

/-! ### The instructions -/

/-- The n bytes from a on. -/
def span (a : W) (n : Nat) (x : W) : Prop := (x - a).toNat < n

/-- What a call of the system may change. -/
def sysWrites (nr a b c d : W) (x : W) : Prop :=
  if nr = 0 ∨ nr = 217 then span b c.toNat x else if nr = 5 then span b 144 x else if nr = 521 ∨ nr = 9 then span a (pages b) x
  else if nr = 25 then span a (pages b) x ∨ span d (pages b) x else False
/-- What it looks at: what `write` gives, the names of files, the pages that are moved; and what it may change, for it may leave a part as it was. -/
def sysReads (nr a b c d : W) (x : W) : Prop :=
  (if nr = 1 then span b c.toNat x else if nr = 257 ∨ nr = 263 then span b 4096 x else False) ∨ sysWrites nr a b c d x

/-- What a thread has for itself. -/
structure Thread where
  pc : Nat
  r : Reg → W
  fl : Option Flags
  io : Io

def Thread.with (t : Thread) (m : W → BitVec 8) : State := ⟨t.pc, t.r, t.fl, ⟨m, t.io⟩⟩

/-- The bytes that an instruction looks at. -/
def Ins.reads (t : Thread) (m : W → BitVec 8) : Ins → W → Prop
  | .load w _ _ a => span (a.at t.r) w
  | .pop _ | .ret => span (t.r 4) 8
  | .fsload _ o => span (t.io.thread + o) 8
  | .slot _ c => span c 8
  | .absload _ a => span a 8
  | .piece i => fun x => ∃ j, jobOf i = some j ∧ ∃ p ∈ j.2.reads m ((pieceRegs i).map t.r), ∃ n < p.2, x = p.1 + BitVec.ofNat 64 n
  | .movs => span (t.r 6) (t.r 1).toNat
  | .sys => match words t.r with | some (nr, a, b, c, d) => sysReads nr a b c d | none => fun _ => False
  | .svc => match words (view true t.r) with | some (nr, a, b, c, d) => sysReads nr a b c d | none => fun _ => False
  | _ => fun _ => False

/-- The bytes that it may change. A piece: the stack below what is in use, and the elements that `axpby` changes; one of `wilds`: all that is not the stack. -/
def Ins.writes (k : Stack) (t : Thread) : Ins → W → Prop
  | .store w a _ => span (a.at t.r) w
  | .push _ | .call _ | .callr _ => span (t.r 4 - 8) 8
  | .slot n _ => fun x => n ≠ 0 ∧ span (t.r 4 - BitVec.ofNat 64 n) 8 x
  | .movs => span (t.r 7) (t.r 1).toNat
  | .piece i => fun x => k.lim ≤ x.toNat ∧ x.toNat < (t.r 4).toNat ∨ wild i = true ∧ ¬ (k.lim ≤ x.toNat ∧ x.toNat < k.top) ∨
      wild i = false ∧ ∃ j, jobOf i = some j ∧ ∃ p ∈ j.2.writes ((pieceRegs i).map t.r), ∃ n < p.2, x = p.1 + BitVec.ofNat 64 n
  | .sys => match words t.r with | some (nr, a, b, c, d) => sysWrites nr a b c d | none => fun _ => False
  | .svc => match words (view true t.r) with | some (nr, a, b, c, d) => sysWrites nr a b c d | none => fun _ => False
  | _ => fun _ => False

def after (t : Thread) (m : W → BitVec 8) : Out → Thread × (W → BitVec 8)
  | .next s => (⟨s.pc, s.r, s.fl, s.mem.io⟩, s.mem.byte)
  | _ => (t, m)
theorem after_ite (t : Thread) (m : W → BitVec 8) (c : Prop) [Decidable c] (a b : Out) : after t m (if c then a else b) = if c then after t m a else after t m b := by
  split <;> rfl
/-- Two runs of a step, on m and on n, that differ only where the step does not write. -/
def Alike (m n : W → BitVec 8) (f : W → Prop) (p q : Thread × (W → BitVec 8)) : Prop :=
  p.1 = q.1 ∧ ∀ x, f x → p.2 x = q.2 x ∨ p.2 x = m x ∧ q.2 x = n x
theorem alike_ite {t : Thread} {m n : W → BitVec 8} {f : W → Prop} {c : Prop} [Decidable c] {a b a' b' : Out}
    (h1 : Alike m n f (after t m a) (after t n a')) (h2 : Alike m n f (after t m b) (after t n b')) :
    Alike m n f (after t m (if c then a else b)) (after t n (if c then a' else b')) := by
  split
  · exact h1
  · exact h2
/-- A step of a thread. One that has ended (its code leads nowhere, it has stopped) stays as it is. -/
noncomputable def Thread.step (code : Nat → Option (Ins × Nat)) (k : Stack) (t : Thread) (m : W → BitVec 8) : Thread × (W → BitVec 8) :=
  after t m (Code.step code k (t.with m))

def Thread.at (code : Nat → Option (Ins × Nat)) (t : Thread) (f : Ins → W → Prop) (x : W) : Prop :=
  match code t.pc with | some (i, _) => f i x | none => False

theorem ld_span (m n : Mem) (a : W) (k : Nat) (h : ∀ x, span a k x → m x = n x) (hk : k ≤ 2 ^ 64) : ld m a k = ld n a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [ld]
    rw [h a (by simp [span]), ih (a + 1) (fun x hx => h x ?_) (by omega)]
    simp only [span] at hx ⊢
    bv_omega

theorem st_beyond (m : Mem) (a : W) (n : Nat) (v : W) (x : W) (h : ¬ span a n x) : st m a n v x = m x := by
  simp only [span] at h; simp only [st, h, ite_false]
theorem st_within (m n : Mem) (a : W) (k : Nat) (v : W) (x : W) (h : span a k x) : st m a k v x = st n a k v x := by
  simp only [span] at h; simp only [st, h, ite_true]

theorem move_io (n : Nat) : ∀ (m : Mem) (d s : W), (m.move n d s).io = m.io := by
  induction n with
  | zero => intro m d s; rfl
  | succ n ih => intro m d s; rw [Mem.move, ih]; rfl

theorem move_out (n : Nat) : ∀ (m : Mem) (d s x : W), n < 2 ^ 64 → ¬ span d n x → (m.move n d s) x = m x := by
  induction n with
  | zero => intro m d s x _ _; rfl
  | succ n ih =>
    intro m d s x hn h
    rw [Mem.move, ih _ _ _ _ (by omega) (by simp only [span] at h ⊢; bv_omega), st_beyond]
    simp only [span] at h ⊢; omega

theorem move_in (n : Nat) : ∀ (m g : Mem) (d s : W), n < 2 ^ 64 → (∀ x, span s n x → m x = g x) → ∀ x, m x = g x ∨ span d n x → (m.move n d s) x = (g.move n d s) x := by
  induction n with
  | zero => intro m g d s _ _ x hx; rcases hx with hx | hx; exact hx; simp [span] at hx
  | succ n ih =>
    intro m g d s hn h x hx
    rw [Mem.move, Mem.move]
    have one : ld m s 1 = ld g s 1 := ld_span _ _ _ _ (fun y hy => h y (by simp only [span] at hy ⊢; omega)) (by omega)
    rw [one]
    have keep : ∀ y, m y = g y → st m d 1 (ld g s 1) y = st g d 1 (ld g s 1) y := fun y hy => by
      simp only [st]; split
      · rfl
      · exact hy
    apply ih _ _ _ _ (by omega)
    · intro y hy; exact keep y (h y (by simp only [span] at hy ⊢; bv_omega))
    · rcases hx with hx | hx
      · exact .inl (keep x hx)
      · by_cases hd : span d 1 x
        · exact .inl (st_within _ _ _ _ _ _ hd)
        · right; simp only [span] at hx hd ⊢; bv_omega

theorem bytes_span (m n : Mem) (a : W) (k : Nat) (h : ∀ x, span a k x → m x = n x) (hk : k < 2 ^ 64) : m.bytes a k = n.bytes a k := by
  simp only [Mem.bytes]
  refine List.map_congr_left fun i hi => h _ ?_
  have := List.mem_range.1 hi
  simp only [span]; bv_omega

/-- A call of the system keeps to its bytes. -/
theorem sys_only (m n : Mem) (nr a b c d : W) (hio : m.io = n.io) (h : ∀ x, sysReads nr a b c d x → m x = n x) :
    match m.sys nr a b c d, n.sys nr a b c d with
    | some (v, m'), some (w, n') => v = w ∧ m'.io = n'.io ∧ (∀ x, sysWrites nr a b c d x → m' x = n' x) ∧ ∀ x, ¬ sysWrites nr a b c d x → m' x = m x
    | none, none => True
    | _, _ => False := by
  have told : ∀ e, (m.told e).answer = (n.told e).answer := fun e => by simp only [Mem.answer, Mem.told, hio]
  have io : ∀ e, (m.told e).io = (n.told e).io := fun e => by simp only [Mem.told, hio]
  -- the bytes that the system gives
  have fill : ∀ (e : Event) (p : W) (l : Nat) (f : Nat → BitVec 8) (S : W → Prop), (∀ x, span p l x → S x) → (∀ x, S x → span p l x ∨ m x = n x) →
      ((m.told e).fill p l f).io = ((n.told e).fill p l f).io ∧ (∀ x, S x → ((m.told e).fill p l f) x = ((n.told e).fill p l f) x) ∧
        ∀ x, ¬ S x → ((m.told e).fill p l f) x = m x := by
    intro e p l f S h1 h2
    refine ⟨io e, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Mem.fill, Mem.told]
      split
      · rfl
      · rename_i hn; exact (h2 x hx).resolve_left hn
    · have : ¬ (x - p).toNat < l := fun hs => hx (h1 x hs)
      simp only [Mem.fill, this, ite_false]; rfl
  have quiet : ∀ (e : Event), (m.told e).answer.1 = (n.told e).answer.1 ∧ (m.told e).io = (n.told e).io ∧ (∀ x, False → (m.told e) x = (n.told e) x) ∧
      ∀ x, ¬ False → (m.told e) x = m x := fun e => ⟨by rw [told], io e, fun _ hf => hf.elim, fun _ _ => rfl⟩
  have old : ∀ x, sysWrites nr a b c d x → m x = n x := fun x hx => h x (.inr hx)
  unfold Mem.sys
  by_cases h1 : nr = 1
  · subst h1
    have : m.bytes b c.toNat = n.bytes b c.toNat := bytes_span _ _ _ _ (fun x hx => h x (.inl (by simpa using hx))) (by omega)
    simp only [ite_true, this, sysWrites, show ¬ ((1 : W) = 0 ∨ (1 : W) = 217) by decide, show ¬ (1 : W) = 5 by decide, show ¬ ((1 : W) = 521 ∨ (1 : W) = 9) by decide,
      show ¬ (1 : W) = 25 by decide, ite_false]
    exact quiet _
  by_cases h0 : nr = 0
  · subst h0
    simp only [show ¬ (0 : W) = 1 by decide, ite_true, ite_false]
    refine ⟨by rw [told], ?_⟩
    rw [told]
    exact fill _ _ _ _ _ (fun x hx => by simp only [sysWrites, true_or, ite_true, span] at hx ⊢; omega) (fun x hx => .inr (old x hx))
  by_cases h3 : nr = 3
  · subst h3
    simp only [sysWrites, show ¬ (3 : W) = 1 by decide, show ¬ (3 : W) = 0 by decide, show ¬ ((3 : W) = 0 ∨ (3 : W) = 217) by decide, show ¬ (3 : W) = 5 by decide,
      show ¬ ((3 : W) = 521 ∨ (3 : W) = 9) by decide, show ¬ (3 : W) = 25 by decide, ite_true, ite_false]
    exact quiet _
  by_cases h231 : nr = 231
  · subst h231
    simp only [sysWrites, show ¬ (231 : W) = 1 by decide, show ¬ (231 : W) = 0 by decide, show ¬ (231 : W) = 3 by decide, show ¬ ((231 : W) = 0 ∨ (231 : W) = 217) by decide,
      show ¬ (231 : W) = 5 by decide, show ¬ ((231 : W) = 521 ∨ (231 : W) = 9) by decide, show ¬ (231 : W) = 25 by decide, ite_true, ite_false]
    exact quiet _
  by_cases h217 : nr = 217
  · subst h217
    simp only [show ¬ (217 : W) = 1 by decide, show ¬ (217 : W) = 0 by decide, show ¬ (217 : W) = 3 by decide, show ¬ (217 : W) = 231 by decide, ite_true, ite_false]
    refine ⟨by rw [told], ?_⟩
    rw [told]
    exact fill _ _ _ _ _ (fun x hx => by simp only [sysWrites, or_true, ite_true, span] at hx ⊢; omega) (fun x hx => .inr (old x hx))
  by_cases h257 : nr = 257
  · subst h257
    have : m.text b = n.text b := by
      unfold Mem.text; rw [bytes_span m n _ _ (fun x hx => h x (.inl (by simpa using hx))) (by omega)]
    simp only [this, sysWrites, show ¬ (257 : W) = 1 by decide, show ¬ (257 : W) = 0 by decide, show ¬ (257 : W) = 3 by decide, show ¬ (257 : W) = 231 by decide,
      show ¬ (257 : W) = 217 by decide, show ¬ ((257 : W) = 0 ∨ (257 : W) = 217) by decide, show ¬ (257 : W) = 5 by decide, show ¬ ((257 : W) = 521 ∨ (257 : W) = 9) by decide,
      show ¬ (257 : W) = 25 by decide, ite_true, ite_false]
    exact quiet _
  by_cases h263 : nr = 263
  · subst h263
    have : m.text b = n.text b := by
      unfold Mem.text; rw [bytes_span m n _ _ (fun x hx => h x (.inl (by simpa using hx))) (by omega)]
    simp only [this, sysWrites, show ¬ (263 : W) = 1 by decide, show ¬ (263 : W) = 0 by decide, show ¬ (263 : W) = 3 by decide, show ¬ (263 : W) = 231 by decide,
      show ¬ (263 : W) = 217 by decide, show ¬ (263 : W) = 257 by decide, show ¬ ((263 : W) = 0 ∨ (263 : W) = 217) by decide, show ¬ (263 : W) = 5 by decide,
      show ¬ ((263 : W) = 521 ∨ (263 : W) = 9) by decide, show ¬ (263 : W) = 25 by decide, ite_true, ite_false]
    exact quiet _
  by_cases h5 : nr = 5
  · subst h5
    simp only [show ¬ (5 : W) = 1 by decide, show ¬ (5 : W) = 0 by decide, show ¬ (5 : W) = 3 by decide, show ¬ (5 : W) = 231 by decide, show ¬ (5 : W) = 217 by decide,
      show ¬ (5 : W) = 257 by decide, show ¬ (5 : W) = 263 by decide, ite_true, ite_false]
    refine ⟨by rw [told], ?_⟩
    rw [told]
    exact fill _ _ _ _ _ (fun x hx => by
      simp only [sysWrites, show ¬ ((5 : W) = 0 ∨ (5 : W) = 217) by decide, ite_true, ite_false]; exact hx) (fun x hx => .inr (old x hx))
  -- pages at a, or nothing
  have at' : ∀ (e : Event) (f : Nat → BitVec 8), (∀ x, sysWrites nr a b c d x ↔ span a (pages b) x) →
      (m.told e).answer.1 = (n.told e).answer.1 ∧ (if (m.told e).answer.1 = a then (m.told e).fill a (pages b) f else m.told e).io =
        (if (n.told e).answer.1 = a then (n.told e).fill a (pages b) f else n.told e).io ∧
      (∀ x, sysWrites nr a b c d x → (if (m.told e).answer.1 = a then (m.told e).fill a (pages b) f else m.told e) x =
        (if (n.told e).answer.1 = a then (n.told e).fill a (pages b) f else n.told e) x) ∧
      ∀ x, ¬ sysWrites nr a b c d x → (if (m.told e).answer.1 = a then (m.told e).fill a (pages b) f else m.told e) x = m x := by
    intro e f hs
    refine ⟨by rw [told], ?_⟩
    rw [told]
    split
    · exact fill _ _ _ _ _ (fun x hx => (hs x).2 hx) (fun x hx => .inr (old x hx))
    · exact ⟨io e, old, fun _ _ => rfl⟩
  by_cases h521 : nr = 521
  · subst h521
    simp only [show ¬ (521 : W) = 1 by decide, show ¬ (521 : W) = 0 by decide, show ¬ (521 : W) = 3 by decide, show ¬ (521 : W) = 231 by decide, show ¬ (521 : W) = 217 by decide,
      show ¬ (521 : W) = 257 by decide, show ¬ (521 : W) = 263 by decide, show ¬ (521 : W) = 5 by decide, ite_true, ite_false]
    have := at' (.file a b c d) (m.told (.file a b c d)).answer.2 (fun x => by
      simp only [sysWrites, show ¬ ((521 : W) = 0 ∨ (521 : W) = 217) by decide, show ¬ (521 : W) = 5 by decide, true_or, ite_true, ite_false])
    rw [show (n.told (.file a b c d)).answer.2 = (m.told (.file a b c d)).answer.2 by rw [told]]
    exact this
  by_cases h9 : nr = 9
  · subst h9
    simp only [show ¬ (9 : W) = 1 by decide, show ¬ (9 : W) = 0 by decide, show ¬ (9 : W) = 3 by decide, show ¬ (9 : W) = 231 by decide, show ¬ (9 : W) = 217 by decide,
      show ¬ (9 : W) = 257 by decide, show ¬ (9 : W) = 263 by decide, show ¬ (9 : W) = 5 by decide, show ¬ (9 : W) = 521 by decide, ite_true, ite_false]
    exact at' (.pages a b) (fun _ => 0) (fun x => by
      simp only [sysWrites, show ¬ ((9 : W) = 0 ∨ (9 : W) = 217) by decide, show ¬ (9 : W) = 5 by decide, or_true, ite_true, ite_false])
  by_cases h25 : nr = 25
  · subst h25
    have hs : ∀ x, sysWrites 25 a b c d x ↔ span a (pages b) x ∨ span d (pages b) x := fun x => by
      simp only [sysWrites, show ¬ ((25 : W) = 0 ∨ (25 : W) = 217) by decide, show ¬ (25 : W) = 5 by decide, show ¬ ((25 : W) = 521 ∨ (25 : W) = 9) by decide, ite_true, ite_false]
    simp only [show ¬ (25 : W) = 1 by decide, show ¬ (25 : W) = 0 by decide, show ¬ (25 : W) = 3 by decide, show ¬ (25 : W) = 231 by decide, show ¬ (25 : W) = 217 by decide,
      show ¬ (25 : W) = 257 by decide, show ¬ (25 : W) = 263 by decide, show ¬ (25 : W) = 5 by decide, show ¬ (25 : W) = 521 by decide, show ¬ (25 : W) = 9 by decide, ite_true, ite_false]
    refine ⟨by rw [told], ?_⟩
    rw [told]
    split
    · refine ⟨io _, fun x hx => ?_, fun x hx => ?_⟩
      · simp only [Mem.remap]
        split
        · rename_i h2
          exact old _ ((hs _).2 (.inl (by simp only [span] at h2 ⊢; rwa [show a + (x - d) - a = x - d by bv_omega])))
        · split
          · rfl
          · exact old x hx
      · rw [hs] at hx
        simp only [span, not_or] at hx
        simp only [Mem.remap, hx.1, hx.2, ite_false]; rfl
    · exact ⟨io _, old, fun _ _ => rfl⟩
  by_cases h28 : nr = 28 ∧ c = 16
  · obtain ⟨e, g⟩ := h28
    subst e; subst g
    simp only [sysWrites, show ¬ (28 : W) = 1 by decide, show ¬ (28 : W) = 0 by decide, show ¬ (28 : W) = 3 by decide, show ¬ (28 : W) = 231 by decide, show ¬ (28 : W) = 217 by decide, show ¬ (28 : W) = 257 by decide, show ¬ (28 : W) = 263 by decide, show ¬ (28 : W) = 5 by decide, show ¬ (28 : W) = 521 by decide, show ¬ (28 : W) = 9 by decide, show ¬ (28 : W) = 25 by decide, show ¬ ((28 : W) = 0 ∨ (28 : W) = 217) by decide,
      show ¬ ((28 : W) = 521 ∨ (28 : W) = 9) by decide, and_self, ite_true, ite_false]
    exact quiet _
  simp only [h1, h0, h3, h231, h217, h257, h263, h5, h521, h9, h25, h28, ite_false]

/-! ### The two theorems -/

/-- A thread of the machine keeps to the bytes that `Ins.reads` and `Ins.writes` say. -/
noncomputable def machine (code : Nat → Option (Ins × Nat)) (k : Stack) : Runner Thread where
  step := Thread.step code k
  reads := fun t m => t.at code (Ins.reads t m)
  writes := fun t => t.at code (Ins.writes k t)
  frame := by
    intro t m x h
    unfold Thread.at at h
    unfold Thread.step Code.step
    simp only [show ∀ m, (t.with m).pc = t.pc from fun _ => rfl]
    cases hc : code t.pc with
    | none => rfl
    | some i =>
      obtain ⟨i, nx⟩ := i
      rw [hc] at h
      cases i with
      | store w a y => rw [after_ite]; split; · rfl
                       exact st_beyond _ _ _ _ _ h
      | push y => rw [after_ite]; split; · rfl
                  exact st_beyond _ _ _ _ _ h
      | call y => rw [after_ite]; split; · rfl
                  exact st_beyond _ _ _ _ _ h
      | callr y => rw [after_ite]; split; · rfl
                   exact st_beyond _ _ _ _ _ h
      | slot n c =>
        rw [after_ite]; split
        · rfl
        · by_cases hn : n = 0
          · simp only [hn, ite_true]; rfl
          · simp only [hn, ite_false]; exact st_beyond _ _ _ _ _ (fun hs => h ⟨hn, hs⟩)
      | movs => rw [after_ite]; split; · rfl
                exact move_out _ _ _ _ _ (by omega) h
      | piece i =>
        rw [after_ite]; split
        · rfl
        rw [after_ite]; split
        · rfl
        · show (if _ then _ else _) = m x
          rw [show (t.with m).r = t.r from rfl, ite_eq_right (fun hs => h (.inl hs))]
          unfold Mem.after
          split
          · rename_i hw
            show (if _ then _ else _) = m x
            rw [ite_eq_left (Classical.byContradiction fun hn => h (.inr (.inl ⟨hw, hn⟩)))]; rfl
          · rename_i hw
            exact made_out (m := (t.with m).mem.asked i _) fun j e p hp a ha g => h (.inr (.inr ⟨by simpa using hw, j, e, p, hp, a, ha, g⟩))
      | sys =>
        simp only [Thread.with, Ins.writes] at h ⊢
        cases hw : words t.r with
        | none => rfl
        | some q =>
          obtain ⟨nr, a, b, c, d⟩ := q
          rw [hw] at h
          dsimp only
          have := sys_only ⟨m, t.io⟩ ⟨m, t.io⟩ nr a b c d rfl (fun _ _ => rfl)
          cases hs : Mem.sys ⟨m, t.io⟩ nr a b c d with
          | none => rfl
          | some q => rw [hs] at this; exact this.2.2.2 x h
      | svc =>
        simp only [Thread.with, Ins.writes] at h ⊢
        cases hw : words (view true t.r) with
        | none => rfl
        | some q =>
          obtain ⟨nr, a, b, c, d⟩ := q
          rw [hw] at h
          dsimp only
          have := sys_only ⟨m, t.io⟩ ⟨m, t.io⟩ nr a b c d rfl (fun _ _ => rfl)
          cases hs : Mem.sys ⟨m, t.io⟩ nr a b c d with
          | none => rfl
          | some q => rw [hs] at this; exact this.2.2.2 x h
      | jcc | jca | set | cset | carry => simp only [Thread.with]; cases t.fl <;> rfl
      | _ => first | rfl | (rw [after_ite]; split <;> rfl)
  only := by
    intro t m n h
    unfold Thread.at at h ⊢
    unfold Thread.step Code.step
    simp only [show ∀ m, (t.with m).pc = t.pc from fun _ => rfl]
    cases hc : code t.pc with
    | none => exact ⟨rfl, fun _ hf => hf.elim⟩
    | some i =>
      obtain ⟨i, nx⟩ := i
      rw [hc] at h
      change Alike m n (Ins.writes k t i) _ _
      replace h : ∀ x, Ins.reads t m i x → m x = n x := h
      have load : ∀ a w, w ≤ 2 ^ 64 → (∀ x, span a w x → m x = n x) → ld ⟨m, t.io⟩ a w = ld ⟨n, t.io⟩ a w := fun a w hw hs => ld_span _ _ _ _ hs hw
      have none : ∀ {a b : Thread × (W → BitVec 8)}, a.1 = b.1 → Alike m n (fun _ => False) a b := fun h => ⟨h, fun _ hf => hf.elim⟩
      have same : ∀ {f : W → Prop}, Alike m n f (after t m .bad) (after t n .bad) :=
        ⟨rfl, fun _ _ => .inr ⟨rfl, rfl⟩⟩
      cases i with
      | store w a y | push y | call y | callr y =>
        dsimp only; refine alike_ite ?_ ?_
        · exact same
        · exact ⟨rfl, fun x hx => .inl (st_within _ _ _ _ _ _ hx)⟩
      | load w sx d a =>
        dsimp only; refine alike_ite ?_ ?_
        · exact same
        · refine none ?_
          show Thread.mk nx (put t.r d (widen w sx (ld ⟨m, t.io⟩ (a.at t.r) w))) t.fl t.io = Thread.mk nx (put t.r d (widen w sx (ld ⟨n, t.io⟩ (a.at t.r) w))) t.fl t.io
          by_cases hw : w ≤ 2 ^ 64
          · rw [load _ _ hw h]
          · have : ∀ x, m x = n x := fun x => h x (by simp only [Ins.reads, span]; omega)
            rw [funext this]
      | pop d | ret | fsload d o | absload d a =>
        dsimp only; refine alike_ite ?_ ?_
        · exact same
        · refine none ?_
          simp only [after, Thread.with]; rw [load _ _ (by omega) h]
      | slot q c =>
        dsimp only; refine alike_ite ?_ ?_
        · exact same
        · by_cases hq : q = 0
          · subst hq
            have e := load c 8 (by omega) h
            refine ⟨?_, fun x hx => (hx.1 rfl).elim⟩
            simp only [after, Thread.with, ite_true]
            rw [e]
          · have e : ld (st ⟨m, t.io⟩ (t.r 4 - BitVec.ofNat 64 q) 8 (t.r 22)) c 8 = ld (st ⟨n, t.io⟩ (t.r 4 - BitVec.ofNat 64 q) 8 (t.r 22)) c 8 :=
              ld_span _ _ _ _ (fun x hx => by
                simp only [st]; split
                · rfl
                · exact h x hx) (by omega)
            refine ⟨?_, fun x hx => .inl ?_⟩
            · simp only [after, Thread.with, hq, ite_false]
              rw [e]; rfl
            · simp only [after, Thread.with, hq, ite_false]
              exact st_within _ _ _ _ _ _ hx.2
      | movs =>
        dsimp only; refine alike_ite ?_ ?_
        · exact same
        · refine ⟨?_, fun x hx => .inl (move_in (t.r 1).toNat ⟨m, t.io⟩ ⟨n, t.io⟩ (t.r 7) (t.r 6) (by omega) h x (.inr hx))⟩
          simp only [after, move_io, Thread.with]
      | piece i =>
        have hs : Seen i m n ((pieceRegs i).map t.r) := fun j e p hp a ha => (h _ ⟨j, e, p, hp, a, ha, rfl⟩).symm
        have hs' : Seen i (t.with m).mem.byte (t.with n).mem.byte ((pieceRegs i).map t.r) := hs
        have hio := asked_same hs' (rfl : (t.with n).mem.io = (t.with m).mem.io)
        have hgiv := gives_same (m := (t.with m).mem.asked i ((pieceRegs i).map t.r)) (m' := (t.with n).mem.asked i ((pieceRegs i).map t.r)) hs' hio
        have hans : ((t.with n).mem.asked i ((pieceRegs i).map t.r)).answer = ((t.with m).mem.asked i ((pieceRegs i).map t.r)).answer := by simp only [Mem.answer, hio]
        dsimp only
        rw [show ∀ m, (t.with m).r = t.r from fun _ => rfl, show ∀ m, (t.with m).r = t.r from fun _ => rfl, calm_same hs']
        refine alike_ite ?_ (alike_ite ?_ ?_)
        · exact same
        · exact same
        · refine ⟨?_, fun x hx => ?_⟩
          · simp only [after, hgiv, hio, after_io]
          · by_cases h1 : k.lim ≤ x.toNat ∧ x.toNat < (t.r 4).toNat
            · left
              show (if _ then _ else _) = (if _ then _ else _)
              rw [ite_eq_left h1, ite_eq_left h1, hio]
            · have h2 := hx.resolve_left h1
              left
              show (if _ then _ else _) = (if _ then _ else _)
              rw [ite_eq_right h1, ite_eq_right h1]
              rcases h2 with h2 | ⟨hw, j, e, p, hp, a, ha, g⟩
              · simp only [Mem.after, h2.1, ite_true]
                rw [ite_eq_right h2.2, ite_eq_right h2.2, hans]
              · simp only [Mem.after, hw, Bool.false_eq_true, ite_false]
                exact (made_same (m := (t.with m).mem.asked i _) (m' := (t.with n).mem.asked i _) hs' hio (h x ⟨j, e, p, writes_reads p hp, a, ha, g⟩).symm).symm
      | sys =>
        simp only [Thread.with, Ins.reads, Ins.writes] at h ⊢
        cases hw : words t.r with
        | none => exact same
        | some q =>
          obtain ⟨nr, a, b, c, d⟩ := q
          rw [hw] at h
          have := sys_only ⟨m, t.io⟩ ⟨n, t.io⟩ nr a b c d rfl h
          dsimp only
          cases hs : Mem.sys ⟨m, t.io⟩ nr a b c d with
          | none =>
            cases hs' : Mem.sys ⟨n, t.io⟩ nr a b c d with
            | none => exact same
            | some q => rw [hs, hs'] at this; exact this.elim
          | some q =>
            cases hs' : Mem.sys ⟨n, t.io⟩ nr a b c d with
            | none => rw [hs, hs'] at this; exact this.elim
            | some q' =>
              rw [hs, hs'] at this
              obtain ⟨h1, h2, h3, _⟩ := this
              exact ⟨by simp only [after, h1, h2], fun x hx => .inl (h3 x hx)⟩
      | svc =>
        simp only [Thread.with, Ins.reads, Ins.writes] at h ⊢
        cases hw : words (view true t.r) with
        | none => exact same
        | some q =>
          obtain ⟨nr, a, b, c, d⟩ := q
          rw [hw] at h
          have := sys_only ⟨m, t.io⟩ ⟨n, t.io⟩ nr a b c d rfl h
          dsimp only
          cases hs : Mem.sys ⟨m, t.io⟩ nr a b c d with
          | none =>
            cases hs' : Mem.sys ⟨n, t.io⟩ nr a b c d with
            | none => exact same
            | some q => rw [hs, hs'] at this; exact this.elim
          | some q =>
            cases hs' : Mem.sys ⟨n, t.io⟩ nr a b c d with
            | none => rw [hs, hs'] at this; exact this.elim
            | some q' =>
              rw [hs, hs'] at this
              obtain ⟨h1, h2, h3, _⟩ := this
              exact ⟨by simp only [after, h1, h2], fun x hx => .inl (h3 x hx)⟩
      | jcc | jca | set | cset | carry => simp only [Thread.with]; cases t.fl <;> exact none rfl
      | _ => first | exact none rfl | (dsimp only; refine alike_ite ?_ ?_ <;> exact none rfl)

/-- Two threads of a program, each from where it stands, on one memory. If in p steps of the first and q of the second, each alone, neither writes a byte that the
other reads or writes, then in whatever order those steps come both end as they do when the first runs before the second, and so does the memory. -/
theorem par_any (code : Nat → Option (Ins × Nat)) (ka kb : Stack) (a b : Thread) (m : W → BitVec 8) (p q : Nat)
    (h : Apart (machine code ka) (machine code kb) p q a b m) (l : List Bool) (hp : l.count true = p) (hq : l.count false = q) :
    both (machine code ka) (machine code kb) l a b m =
      (((machine code ka).alone p a m).1, (machine code kb).alone q b ((machine code ka).alone p a m).2) := any_order h l hp hq

end Ki.Code.Threads
