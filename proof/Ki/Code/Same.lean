import Ki.Code.Gguf
/-! What a piece for `dot` or for printing comes to depends on the bytes that it looks at (`Job.reads`), and on no others. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Code
open Vec (gsize)

theorem at_block (a : W) (k z i : Nat) : a + BitVec.ofNat 64 k * BitVec.ofNat 64 z + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (z * k + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]
theorem in_block {k n z i : Nat} (h : k < n) (hi : i < z) : z * k + i < z * n := by
  have : z * (k + 1) ≤ z * n := Nat.mul_le_mul_left z h
  rw [Nat.mul_succ] at this; omega
theorem at_wide (a : W) (j z i : Nat) : a + BitVec.ofNat 64 (z * j) + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (z * j + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem lanes_congr {α} {add : α → α → α} {z : α} {f g : Nat → α} {w k : Nat} (hk : k < w) : ∀ {q}, (∀ j < w * q, f j = g j) → Vec.lanes add z f w k q = Vec.lanes add z g w k q
  | 0, _ => rfl
  | q + 1, h => by
    rw [Nat.mul_succ] at h
    rw [Vec.lanes, Vec.lanes, lanes_congr hk fun j hj => h j (by omega), h (w * q + k) (by omega)]
theorem rest_congr {α} {add : α → α → α} {x : α} {f g : Nat → α} {i : Nat} : ∀ {n}, (∀ j < i + n, f j = g j) → Vec.rest add x f i n = Vec.rest add x g i n
  | 0, _ => rfl
  | n + 1, h => by rw [Vec.rest, Vec.rest, rest_congr fun j hj => h j (by omega), h (i + n) (by omega)]

variable {m m' : W → BitVec 8}

theorem dot64_congr (E : Vec.Env) {a b : W} {n : Nat} (h : ∀ j < n, Vec.elem64 m' a j = Vec.elem64 m a j ∧ Vec.elem64 m' b j = Vec.elem64 m b j) : Vec.dot64 E m' a b n = Vec.dot64 E m a b n := by
  have f : ∀ j < n, E.mul64 (Vec.elem64 m' a j) (Vec.elem64 m' b j) = E.mul64 (Vec.elem64 m a j) (Vec.elem64 m b j) := fun j hj => by rw [(h j hj).1, (h j hj).2]
  have l : ∀ k < 8, _ := fun k hk => lanes_congr (add := E.add64) (z := 0) hk (q := n / 8) fun j hj => f j (by omega)
  simp only [Vec.dot64]
  rw [l 0 (by omega), l 1 (by omega), l 2 (by omega), l 3 (by omega), l 4 (by omega), l 5 (by omega), l 6 (by omega), l 7 (by omega)]
  exact rest_congr fun j hj => f j (by omega)
theorem dot32_congr (add mul mulr : BitVec 32 → BitVec 32 → BitVec 32) {a b : W} {n : Nat} (h : ∀ j < n, Vec.elem32 m' a j = Vec.elem32 m a j ∧ Vec.elem32 m' b j = Vec.elem32 m b j) :
    Vec.dot32 add mul mulr m' a b n = Vec.dot32 add mul mulr m a b n := by
  have l : ∀ k < 4, _ := fun k hk => lanes_congr (add := add) (z := 0) (f := fun j => mul (Vec.elem32 m' a j) (Vec.elem32 m' b j)) (g := fun j => mul (Vec.elem32 m a j) (Vec.elem32 m b j)) hk (q := n / 4)
    fun j hj => by rw [(h j (by omega)).1, (h j (by omega)).2]
  simp only [Vec.dot32]
  rw [l 0 (by omega), l 1 (by omega), l 2 (by omega), l 3 (by omega)]
  exact rest_congr fun j hj => by rw [(h j (by omega)).1, (h j (by omega)).2]

/-! ### `axpby` changes the bytes of its first array and no others -/
theorem st4_out {m : W → BitVec 8} {a q : W} {x : BitVec 32} (h : ∀ i < 4, q ≠ a + BitVec.ofNat 64 i) : Vec.st4 m a x q = m q := by
  unfold Vec.st4
  split
  · rename_i g; exact absurd (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega) (h _ g)
  · rfl
theorem four_on (y : W) (i : Nat) : y + 4 + BitVec.ofNat 64 i = y + BitVec.ofNat 64 (i + 4) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i)]; rfl
theorem axpby_out (E : Vec.Env) {a b : BitVec 32} {q : W} : ∀ {n : Nat} {m : W → BitVec 8} {y x : W}, (∀ i < 4 * n, q ≠ y + BitVec.ofNat 64 i) → Vec.axpby E m y x a b n q = m q
  | 0, _, _, _, _ => rfl
  | n + 1, m, y, x, h => by
    rw [Vec.axpby, axpby_out E fun i hi => by rw [four_on]; exact h _ (by omega)]
    exact st4_out fun i hi => h i (by omega)
theorem axpby_congr (E : Vec.Env) {a b : BitVec 32} : ∀ {n : Nat} {m m' : W → BitVec 8} {y x : W}, (∀ i < 4 * n, m' (y + BitVec.ofNat 64 i) = m (y + BitVec.ofNat 64 i)) →
    (∀ i < 4 * n, m' (x + BitVec.ofNat 64 i) = m (x + BitVec.ofNat 64 i)) → ∀ {q : W}, m' q = m q → Vec.axpby E m' y x a b n q = Vec.axpby E m y x a b n q
  | 0, _, _, _, _, _, _, _, h => h
  | n + 1, m, m', y, x, h1, h2, q, h => by
    have s : ∀ (v : BitVec 32) {z : W}, m' z = m z → Vec.st4 m' y v z = Vec.st4 m y v z := fun v z hz => by simp only [Vec.st4, hz]
    rw [Vec.axpby, Vec.axpby, Vec.ld_congr (a := y) (n := 4) fun i hi => h1 i (by omega), Vec.ld_congr (a := x) (n := 4) fun i hi => h2 i (by omega)]
    exact axpby_congr E (fun i hi => s _ (by rw [four_on]; exact h1 _ (by omega))) (fun i hi => s _ (by rw [four_on]; exact h2 _ (by omega))) (s _ h)
theorem each_out (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) {q : W} : ∀ {n : Nat} {m : W → BitVec 8} {y x p : W}, (∀ i < 4 * n, q ≠ y + BitVec.ofNat 64 i) → Vec.each f m y x p n q = m q
  | 0, _, _, _, _, _ => rfl
  | n + 1, m, y, x, p, h => by
    rw [Vec.each, each_out f fun i hi => by rw [four_on]; exact h _ (by omega)]
    exact st4_out fun i hi => h i (by omega)
theorem each_congr (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) : ∀ {n : Nat} {m m' : W → BitVec 8} {y x p : W}, (∀ i < 4 * n, m' (y + BitVec.ofNat 64 i) = m (y + BitVec.ofNat 64 i)) →
    (∀ i < 4 * n, m' (x + BitVec.ofNat 64 i) = m (x + BitVec.ofNat 64 i)) → (∀ i < 4 * n, m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) → ∀ {q : W}, m' q = m q → Vec.each f m' y x p n q = Vec.each f m y x p n q
  | 0, _, _, _, _, _, _, _, _, _, h => h
  | n + 1, m, m', y, x, p, h1, h2, h3, q, h => by
    have s : ∀ (v : BitVec 32) {z : W}, m' z = m z → Vec.st4 m' y v z = Vec.st4 m y v z := fun v z hz => by simp only [Vec.st4, hz]
    rw [Vec.each, Vec.each, Vec.ld_congr (a := y) (n := 4) fun i hi => h1 i (by omega), Vec.ld_congr (a := x) (n := 4) fun i hi => h2 i (by omega), Vec.ld_congr (a := p) (n := 4) fun i hi => h3 i (by omega)]
    exact each_congr f (fun i hi => s _ (by rw [four_on]; exact h1 _ (by omega))) (fun i hi => s _ (by rw [four_on]; exact h2 _ (by omega))) (fun i hi => s _ (by rw [four_on]; exact h3 _ (by omega))) (s _ h)

/-- The bytes that piece job j looks at are the same in m and m'. -/
def Alike (j : Job) (m m' : W → BitVec 8) (as : List W) : Prop := ∀ p ∈ j.reads m as, ∀ n < p.2, m' (p.1 + BitVec.ofNat 64 n) = m (p.1 + BitVec.ofNat 64 n)

theorem ld_wide {a : W} {z n : Nat} (h : ∀ i < z * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) {j : Nat} (hj : j < n) :
    Vec.ld m' (a + BitVec.ofNat 64 (z * j)) z = Vec.ld m (a + BitVec.ofNat 64 (z * j)) z :=
  Vec.ld_congr fun i hi => by rw [at_wide]; exact h _ (in_block hj hi)
theorem ld_scale {a : W} {n : Nat} (h : ∀ i < 4 * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) {k : Nat} (hk : k < n) :
    Vec.ld m' (a + BitVec.ofNat 64 k * 4) 4 = Vec.ld m (a + BitVec.ofNat 64 k * 4) 4 :=
  Vec.ld_congr fun i hi => by rw [show (4 : W) = BitVec.ofNat 64 4 from rfl, at_block]; exact h _ (in_block hk hi)
theorem of_block {a : W} {z n : Nat} (h : ∀ i < z * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) {k : Nat} (hk : k < n) :
    ∀ i < z, m' (a + BitVec.ofNat 64 k * BitVec.ofNat 64 z + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 k * BitVec.ofNat 64 z + BitVec.ofNat 64 i) := fun i hi => by
  rw [at_block]; exact h _ (in_block hk hi)

theorem q8_same {a b : W} {n : Nat} (h1 : ∀ i < 32 * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) (h2 : ∀ i < 32 * n, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) :
    ∀ k < n, Vec.bsum Vec.w8 m' (a + BitVec.ofNat 64 k * 32) (b + BitVec.ofNat 64 k * 32) = Vec.bsum Vec.w8 m (a + BitVec.ofNat 64 k * 32) (b + BitVec.ofNat 64 k * 32) := fun k hk =>
  Vec.bsum_congr (fun i hi => by simp only [Vec.w8]; have e : m' (a + BitVec.ofNat 64 k * 32 + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 k * 32 + BitVec.ofNat 64 i) := of_block h1 hk i hi; rw [e]) (of_block h2 hk)
theorem q4_same {a b : W} {n : Nat} (h1 : ∀ i < 16 * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) (h2 : ∀ i < 32 * n, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) :
    ∀ k < n, Vec.bsum (Vec.w4 8) m' (a + BitVec.ofNat 64 k * 16) (b + BitVec.ofNat 64 k * 32) = Vec.bsum (Vec.w4 8) m (a + BitVec.ofNat 64 k * 16) (b + BitVec.ofNat 64 k * 32) := fun k hk =>
  Vec.bsum_congr (fun i hi => by
    simp only [Vec.w4]
    split
    · rename_i h; have e : m' (a + BitVec.ofNat 64 k * 16 + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 k * 16 + BitVec.ofNat 64 i) := of_block h1 hk i h; rw [e]
    · have e : m' (a + BitVec.ofNat 64 k * 16 + BitVec.ofNat 64 (i - 16)) = m (a + BitVec.ofNat 64 k * 16 + BitVec.ofNat 64 (i - 16)) := of_block h1 hk (i - 16) (by omega); rw [e]) (of_block h2 hk)
theorem gguf_same (E : Vec.Env) (cvt mulr) {ty : Nat} {a b sb : W} {n : Nat} (h1 : ∀ i < (gsize ty).toNat * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h2 : ∀ i < 32 * n, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h3 : ∀ i < 4 * n, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    Vec.dotg E cvt mulr ty m' a b sb n = Vec.dotg E cvt mulr ty m a b sb n :=
  Vec.blocks_congr fun k hk => Vec.gval_congr E cvt mulr ty (by have := of_block h1 hk; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this; exact this) (of_block h2 hk) (of_block h3 hk)

theorem str_same {s : W} (h : Alike .str m m' [s]) : Vec.ld m' s 8 = Vec.ld m s 8 := Vec.ld_congr fun i hi => h (s, 8) (by simp [Job.reads]) i hi

theorem reads_same {j : Job} {as : List W} (h : Alike j m m' as) : j.reads m' as = j.reads m as := by
  unfold Job.reads; split <;> first | (rw [str_same h]; done) | rfl
theorem takes_same {j : Job} {as : List W} (h : Alike j m m' as) : j.takes m' as = j.takes m as := by
  unfold Job.takes; split <;> first | (rw [str_same h]; done) | rfl
theorem text_same {j : Job} {as : List W} (h : Alike j m m' as) : j.text m' as = j.text m as := by
  unfold Job.text; split
  · rename_i s
    have e := str_same h
    have g : ∀ i < (Vec.ld m s 8).toNat, m' (s + 8 + BitVec.ofNat 64 i) = m (s + 8 + BitVec.ofNat 64 i) := h (s + 8, (Vec.ld m s 8).toNat) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [e]
    exact congrArg some (congrArg (· ++ _) (List.map_congr_left fun i hi => g i (List.mem_range.1 hi)))
  · rfl
  · rfl
  · rfl
theorem sum_same (E : Vec.Env) (b : Bool) {j : Job} {M : Mach} {as : List W} (h : Alike j m m' as) : j.sum E b m' M as = j.sum E b m M as := by
  unfold Alike at h
  unfold Job.sum
  split
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [Vec.dot8_congr _ fun j hj => ⟨h.1 j hj, h.2 j hj⟩]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [dot32_congr _ _ _ fun j hj => ⟨ld_wide h.1 hj, ld_wide h.2 hj⟩]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [dot32_congr _ _ _ fun j hj => ⟨ld_wide h.1 hj, ld_wide h.2 hj⟩]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [dot64_congr _ fun j hj => ⟨ld_wide h.1 hj, ld_wide h.2 hj⟩]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [Vec.dotq_congr _ _ _ _ _ _ _ _ _ _ _ (q8_same h.1 h.2.1) (fun k hk => ld_scale h.2.2.1 hk) fun k hk => ld_scale h.2.2.2 hk]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [Vec.dotq_congr _ _ _ _ _ _ _ _ _ _ _ (q8_same h.1 h.2.1) (fun k hk => ld_scale h.2.2.1 hk) fun k hk => ld_scale h.2.2.2 hk]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [Vec.dotq_congr _ _ _ _ _ _ _ _ _ _ _ (q4_same h.1 h.2.1) (fun k hk => ld_scale h.2.2.1 hk) fun k hk => ld_scale h.2.2.2 hk]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [Vec.dotq_congr _ _ _ _ _ _ _ _ _ _ _ (q4_same h.1 h.2.1) (fun k hk => ld_scale h.2.2.1 hk) fun k hk => ld_scale h.2.2.2 hk]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [gguf_same _ _ _ h.1 h.2.1 h.2.2]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [Vec.dotk_congr _ _ _ h.1 h.2.1 h.2.2]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [Vec.dotk5_congr _ _ _ h.1 h.2.1 h.2.2]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [Vec.dotk6_congr _ _ _ h.1 h.2.1 h.2.2]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [Vec.dotk20_congr _ _ _ h.1 h.2.1 h.2.2]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [Vec.dotk1_congr _ _ _ h.1 h.2.1 h.2.2]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [gguf_same _ _ _ h.1 h.2.1 h.2.2]
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    rw [gguf_same _ _ _ h.1 h.2.1 h.2.2]
  · rfl

theorem writes_reads {j : Job} {as : List W} : ∀ p ∈ j.writes as, p ∈ j.reads m as := by
  unfold Job.writes; split
  iterate 5 (· intro p hp; rw [List.mem_singleton] at hp; subst hp; simp [Job.reads])
  · intro p hp; cases hp
theorem makes_out (E : Vec.Env) {j : Job} {as : List W} {x : W} (h : ∀ p ∈ j.writes as, ∀ n < p.2, x ≠ p.1 + BitVec.ofNat 64 n) : j.makes E m as x = m x := by
  unfold Job.makes; split
  · exact axpby_out E (h (_, _) (List.mem_singleton.2 rfl))
  · exact each_out _ (h (_, _) (List.mem_singleton.2 rfl))
  · exact each_out _ (h (_, _) (List.mem_singleton.2 rfl))
  · exact ite_eq_right fun g => h (_, _) (List.mem_singleton.2 rfl) _ g.2 (by bv_omega)
  · exact ite_eq_right fun g => h (_, _) (List.mem_singleton.2 rfl) _ g.2 (by bv_omega)
  · rfl
theorem makes_same (E : Vec.Env) {j : Job} {as : List W} (h : Alike j m m' as) {x : W} (e : m' x = m x) : j.makes E m' as x = j.makes E m as x := by
  unfold Alike at h
  unfold Job.makes; split
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    exact axpby_congr E h.1 h.2 e
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    exact each_congr _ h.1 h.2.1 h.2.2 e
  · simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    exact each_congr _ h.1 h.2 h.2 e
  · rename_i y x n
    simp only [Job.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    unfold Vec.moved
    split
    · rename_i g; have := h.2 _ g.2; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · exact e
  · unfold Vec.filled; split
    · rfl
    · exact e
  · exact e

/-- The same for a piece, whatever it is for. -/
def Seen (k : Nat) (m m' : W → BitVec 8) (as : List W) : Prop := ∀ j, jobOf k = some j → Alike j.2 m m' as

theorem calm_same {k : Stack} {i : Nat} {as : List W} (h : Seen i m m' as) : k.calm i m' as = k.calm i m as := by
  unfold Stack.calm
  split
  · rfl
  · rename_i j e
    have := h _ e
    simp only at this ⊢
    rw [reads_same this, takes_same this]
theorem asked_same {i : Nat} {as : List W} {m m' : Mem} (h : Seen i m m' as) (hio : m'.io = m.io) : (m'.asked i as).io = (m.asked i as).io := by
  have : ((jobOf i).bind fun j => j.2.text m' as) = (jobOf i).bind fun j => j.2.text m as := by
    cases e : jobOf i with
    | none => rfl
    | some j => simp only [Option.bind_some]; exact text_same (h _ e)
  simp only [Mem.asked, Mem.told, this, hio]
theorem gives_same {i : Nat} {as : List W} {m m' : Mem} (h : Seen i m m' as) (hio : m'.io = m.io) : m'.gives i as = m.gives i as := by
  have ha : m'.answer = m.answer := by simp only [Mem.answer, hio]
  unfold Mem.gives
  rw [ha, hio]
  cases e : jobOf i with
  | none => rfl
  | some j => rw [Option.bind_some, Option.bind_some, sum_same _ _ (h _ e)]
theorem asked_byte (m : Mem) (i : Nat) (as : List W) : (m.asked i as).byte = m.byte := rfl

/-- A piece that may be run sees nothing of the stack: two memories that are the same outside of it are the same to it. -/
theorem calm_sees {k : Stack} {i : Nat} {as : List W} (c : k.calm i m as = true) (h : ∀ x : W, ¬ (k.lim ≤ x.toNat ∧ x.toNat < k.top) → m' x = m x) : Seen i m m' as := by
  intro j e p hp n hn
  unfold Stack.calm at c
  rw [e] at c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  exact h _ fun g => (c.2 p hp).1 ⟨n, hn, by omega, g.2⟩

theorem made_out {m : Mem} {i : Nat} {as : List W} {x : W} (h : ∀ j, jobOf i = some j → ∀ p ∈ j.2.writes as, ∀ n < p.2, x ≠ p.1 + BitVec.ofNat 64 n) : m.made i as x = m x := by
  unfold Mem.made
  cases e : jobOf i with
  | none => rfl
  | some j => exact makes_out _ (h _ e)
theorem made_same {m m' : Mem} {i : Nat} {as : List W} (h : Seen i m m' as) (hio : m'.io = m.io) {x : W} (e : m' x = m x) : m'.made i as x = m.made i as x := by
  unfold Mem.made
  cases g : jobOf i with
  | none => exact e
  | some j => simp only [hio]; exact makes_same _ (h _ g) e
/-- What a piece makes of the stack: nothing, if it may be run. -/
theorem calm_made {k : Stack} {i : Nat} {as : List W} {m : Mem} (c : k.calm i m as = true) {x : W} (h : k.lim ≤ x.toNat ∧ x.toNat < k.top) : m.made i as x = m x :=
  made_out fun j e p hp n hn g => by
    unfold Stack.calm at c
    rw [e] at c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    exact (c.2 p (writes_reads p hp)).1 ⟨n, hn, by rw [← g]; have := h.1; omega, by rw [← g]; exact h.2⟩

theorem after_io (m : Mem) (k lo hi : Nat) (as : List W) : (m.after k lo hi as).io = m.io := by
  unfold Mem.after; split <;> rfl

end Ki.Code
