import Ki.Check
/-!
What a yes of the checker means (`checked_never_wrong`, at the end): a function called where its `:pre` holds never comes to a
check that was left out and would have failed, whatever its arguments and the memory are and however long it runs; and what it
returns keeps its `:post`.
-/
namespace Ki

theorem look_lt (env ws : Env) (i : Nat) (h : i < env.length) : look (env ++ ws) i = look env i := by
  simp [look, List.getElem?_append_left h]

theorem look_new (env : Env) (v : Val) : look (env ++ [v]) env.length = v := by simp [look]

theorem Atom.fits_eval (env ws : Env) (h g : Heap) (a : Atom) (ha : a.fits env.length = true) :
    a.eval (env ++ ws, g) = a.eval (env, h) := by
  cases a with
  | lit n => rfl
  | var i => simp only [Atom.fits, decide_eq_true_eq] at ha; exact look_lt env ws i ha

theorem Term.fits_eval (env ws : Env) (h : Heap) (t : Term) (ht : t.fits env.length = true) :
    t.eval (env ++ ws, h) = t.eval (env, h) := by
  induction t with
  | lit n => rfl
  | val i => simp only [Term.fits, decide_eq_true_eq] at ht; simp only [Term.eval, look_lt env ws i ht]
  | len i => simp only [Term.fits, decide_eq_true_eq] at ht; simp only [Term.eval, look_lt env ws i ht]
  | mem t k a i ih =>
    simp only [Term.fits, Bool.and_eq_true] at ht
    simp only [Term.eval, ih ht.2, Atom.fits_eval env ws h h a ht.1]
  | add a b iha ihb => simp only [Term.fits, Bool.and_eq_true] at ht; simp only [Term.eval, iha ht.1, ihb ht.2]
  | sub a b iha ihb => simp only [Term.fits, Bool.and_eq_true] at ht; simp only [Term.eval, iha ht.1, ihb ht.2]
  | mul k a ih => simp only [Term.fits] at ht; simp only [Term.eval, ih ht]

theorem Cond.fits_eval (env ws : Env) (h : Heap) (c : Cond) (hc : c.fits env.length = true) :
    c.eval (env ++ ws, h) = c.eval (env, h) := by
  induction c with
  | tt => rfl
  | ff => rfl
  | le a b => simp only [Cond.fits, Bool.and_eq_true] at hc; simp only [Cond.eval, Term.fits_eval env ws h _ hc.1, Term.fits_eval env ws h _ hc.2]
  | and a b iha ihb => simp only [Cond.fits, Bool.and_eq_true] at hc; simp only [Cond.eval, iha hc.1, ihb hc.2]
  | or a b iha ihb => simp only [Cond.fits, Bool.and_eq_true] at hc; simp only [Cond.eval, iha hc.1, ihb hc.2]
  | not a ih => simp only [Cond.fits] at hc; simp only [Cond.eval, ih hc]

theorem Atom.num_eval (env : Sta) (a : Atom) : a.num.eval env = (a.eval env).toNum := by cases a <;> rfl
theorem Atom.len_eval (env : Sta) (a : Atom) : a.len.eval env = (a.eval env).toLen := by cases a <;> rfl

/-! ### Memory -/

/-- Of the memory only what w names is another. -/
def Same (w : Touch) (h g : Heap) : Prop := ∀ k l j, w.hits k j = false → g.mem k l j = h.mem k l j

theorem Same.refl (w : Touch) (h : Heap) : Same w h h := fun _ _ _ _ => rfl

theorem Same.trans {w : Touch} {a b c : Heap} (h1 : Same w a b) (h2 : Same w b c) : Same w a c :=
  fun k l j hk => (h2 k l j hk).trans (h1 k l j hk)

theorem Same.more {a b : Touch} {h g : Heap} (hs : Same a h g) (hab : ∀ k j, a.hits k j = true → b.hits k j = true) : Same b h g := by
  intro k l j hk
  apply hs k l j
  cases ha : a.hits k j with
  | false => rfl
  | true => rw [hab k j ha] at hk; cases hk

theorem hits_flat (a : Touch) (k j : Nat) (h : a.hits k j = true) : a.flat.all = true ∨ a.flat.ks.testBit k = true := by
  simp only [Touch.hits, Touch.has, Bool.or_eq_true, beq_iff_eq] at h
  unfold Touch.flat
  cases hs : a.spot with
  | none => rw [hs] at h; rcases h with h | h; exact h; cases h
  | some p =>
    obtain ⟨m, i⟩ := p
    rw [hs] at h
    simp only [Nat.testBit_or, Bool.or_eq_true]
    rcases h with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · injection h with h; injection h with h1 _; subst h1; exact .inr (.inr Nat.testBit_two_pow_self)

theorem hits_join (a b : Touch) (k j : Nat) (h : a.hits k j = true ∨ b.hits k j = true) : (a.join b).hits k j = true := by
  have none (k j : Nat) : Touch.none.hits k j = false := by simp [Touch.hits, Touch.has, Touch.none]
  unfold Touch.join
  split
  · rename_i hs
    simp only [Touch.hits, Touch.has, Nat.testBit_or, Bool.or_eq_true] at h ⊢
    rw [← hs] at h
    rcases h with ((h | h) | h) | ((h | h) | h) <;> simp [h]
  · split
    · rename_i hb; subst hb; rw [none] at h; simpa using h
    · split
      · rename_i ha; subst ha; rw [none] at h; simpa using h
      · simp only [Touch.hits, Touch.has, Nat.testBit_or, Bool.or_eq_true]
        rcases h with h | h <;> rcases hits_flat _ k j h with h | h <;> simp [h]

theorem Same.left {a b : Touch} {h g : Heap} (hs : Same a h g) : Same (a.join b) h g :=
  hs.more fun k j hk => hits_join a b k j (.inl hk)

theorem Same.right {a b : Touch} {h g : Heap} (hs : Same b h g) : Same (a.join b) h g :=
  hs.more fun k j hk => hits_join a b k j (.inr hk)

theorem Same.sub {a b : Touch} {h g : Heap} (hs : Same a h g) (hab : a.sub b = true) : Same b h g := by
  refine hs.more fun k j hk => ?_
  simp only [Touch.sub, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hab
  simp only [Touch.hits, Touch.has, Bool.or_eq_true]
  rcases hab with hab | ⟨h1, h2⟩
  · exact .inl (.inl hab)
  · rcases hits_flat a k j hk with h | h
    · rw [h1] at h; cases h
    · refine .inl (.inr ?_); rw [← h2, Nat.testBit_or, h]; rfl

theorem hits_one (k j : Nat) : (Touch.one k).hits k j = true := by simp [Touch.hits, Touch.has, Touch.one, Nat.testBit_two_pow_self]

theorem Same.write (h : Heap) (k l i : Nat) (v : Val) : Same (.one k) h (h.write k l i v) := by
  intro m l' j hm
  have : m ≠ k := by intro e; subst e; rw [hits_one] at hm; cases hm
  simp [Heap.write, this]

theorem Same.cell (env : Sta) (h : Heap) (k l : Nat) (i : Atom) (v : Val) (n : Int) (hi : i.eval env = .num n) :
    Same (.cell k i) h (h.write k l n.toNat v) := by
  cases i with
  | var i => exact Same.write h k l _ v
  | lit m =>
    have hi : m = n := by simp only [Atom.eval] at hi; injection hi
    subst hi
    intro m' l' j hm
    simp only [Touch.hits, Touch.cell, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hm
    have : ¬ (m' = k ∧ l' = l ∧ j = m.toNat) := by
      rintro ⟨h1, _, h2⟩; subst h1; subst h2; exact hm.2 rfl
    simp only [Heap.write, this, ite_false]

theorem Same.make (h : Heap) (k : Nat) (v : Val) : Same (.one k) h (h.make k v) := by
  intro m l' j hm
  have : m ≠ k := by intro e; subst e; rw [hits_one] at hm; cases hm
  simp [Heap.make, this]

theorem Same.only (h g : Heap) (w : Touch) : Same w h (h.only w g) := by
  intro k l j hk; simp [Heap.only, hk]

theorem Term.clean_eval (env : Env) {w : Touch} {h g : Heap} (hs : Same w h g) (t : Term) (ht : t.clean w = true) :
    t.eval (env, g) = t.eval (env, h) := by
  induction t with
  | lit n => rfl
  | val i => rfl
  | len i => rfl
  | mem t k a i ih =>
    simp only [Term.clean, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at ht
    have : a.eval (env, g) = a.eval (env, h) := by cases a <;> rfl
    have hit : w.hits k (i.eval (env, h)).toNat = false := by
      simp only [Touch.hits, ht.1.1, Bool.false_or, beq_eq_false_iff_ne, ne_eq]
      intro e
      have h2 := ht.2
      rw [e] at h2
      simp only [bne_self_eq_false, Bool.false_or] at h2
      cases i with
      | lit n => simp [Term.eval] at h2
      | _ => cases h2
    simp only [Term.eval, ih ht.1.2, this, hs k _ _ hit]
  | add a b iha ihb => simp only [Term.clean, Bool.and_eq_true] at ht; simp only [Term.eval, iha ht.1, ihb ht.2]
  | sub a b iha ihb => simp only [Term.clean, Bool.and_eq_true] at ht; simp only [Term.eval, iha ht.1, ihb ht.2]
  | mul k a ih => simp only [Term.clean] at ht; simp only [Term.eval, ih ht]

theorem Cond.clean_eval (env : Env) {w : Touch} {h g : Heap} (hs : Same w h g) (c : Cond) (hc : c.clean w = true) :
    c.eval (env, g) = c.eval (env, h) := by
  induction c with
  | tt => rfl
  | ff => rfl
  | le a b => simp only [Cond.clean, Bool.and_eq_true] at hc; simp only [Cond.eval, Term.clean_eval env hs _ hc.1, Term.clean_eval env hs _ hc.2]
  | and a b iha ihb => simp only [Cond.clean, Bool.and_eq_true] at hc; simp only [Cond.eval, iha hc.1, ihb hc.2]
  | or a b iha ihb => simp only [Cond.clean, Bool.and_eq_true] at hc; simp only [Cond.eval, iha hc.1, ihb hc.2]
  | not a ih => simp only [Cond.clean] at hc; simp only [Cond.eval, ih hc]

/-! ### Parameters -/

/-- The environment that `inst base args` speaks of. -/
def under (env : Env) (h : Heap) (base : Nat) (args : List Atom) : Env := env.take base ++ args.map (Atom.eval (env, h))

theorem look_under (env : Env) (h : Heap) (base : Nat) (args : List Atom) (hb : base ≤ env.length) (j : Nat) :
    look (under env h base args) j =
      if j < base then look env j else match args[j - base]? with | some a => a.eval (env, h) | none => .unit := by
  have hl : (env.take base).length = base := by simp [Nat.min_eq_left hb]
  simp only [look, under]
  split
  · rename_i h
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h]
  · rename_i h
    rw [List.getElem?_append_right (by omega), hl, List.getElem?_map]
    cases args[j - base]? <;> rfl

theorem Atom.inst_eval (env : Env) (h : Heap) (base : Nat) (args : List Atom) (hb : base ≤ env.length) (a : Atom) :
    ((a.inst base args).eval (env, h)).toLoc = (a.eval (under env h base args, h)).toLoc := by
  cases a with
  | lit n => rfl
  | var j =>
    show _ = (look (under env h base args) j).toLoc
    rw [look_under env h base args hb]
    simp only [Atom.inst]
    split
    · rfl
    · cases args[j - base]? <;> rfl

theorem Term.inst_eval (env : Env) (h : Heap) (base : Nat) (args : List Atom) (hb : base ≤ env.length) (t : Term) :
    (t.inst base args).eval (env, h) = t.eval (under env h base args, h) := by
  induction t with
  | lit n => rfl
  | val j =>
    simp only [Term.inst, Term.eval, look_under env h base args hb]
    split
    · rfl
    · cases args[j - base]? <;> simp [Term.eval, Atom.num_eval, Val.toNum]
  | len j =>
    simp only [Term.inst, Term.eval, look_under env h base args hb]
    split
    · rfl
    · cases args[j - base]? <;> simp [Term.eval, Atom.len_eval, Val.toLen]
  | mem t k a i ih => simp only [Term.inst, Term.eval, ih, Atom.inst_eval env h base args hb]
  | add a b iha ihb => simp only [Term.inst, Term.eval, iha, ihb]
  | sub a b iha ihb => simp only [Term.inst, Term.eval, iha, ihb]
  | mul k a ih => simp only [Term.inst, Term.eval, ih]

theorem Cond.inst_eval (env : Env) (h : Heap) (base : Nat) (args : List Atom) (hb : base ≤ env.length) (c : Cond) :
    (c.inst base args).eval (env, h) = c.eval (under env h base args, h) := by
  induction c with
  | tt => rfl
  | ff => rfl
  | le a b => simp only [Cond.inst, Cond.eval, Term.inst_eval env h base args hb]
  | and a b iha ihb => simp only [Cond.inst, Cond.eval, iha, ihb]
  | or a b iha ihb => simp only [Cond.inst, Cond.eval, iha, ihb]
  | not a ih => simp only [Cond.inst, Cond.eval, ih]

/-- All of F holds. -/
def All (env : Sta) (F : List Cond) : Prop := ∀ c ∈ F, c.eval env = true

theorem All.cons {env : Sta} {F : List Cond} {c : Cond} (hc : c.eval env = true) (h : All env F) : All env (c :: F) := by
  intro d hd; rcases List.mem_cons.1 hd with rfl | hd
  · exact hc
  · exact h d hd

theorem All.append {env : Sta} {F G : List Cond} (hF : All env F) (hG : All env G) : All env (F ++ G) := by
  intro c hc; rcases List.mem_append.1 hc with h | h
  · exact hF c h
  · exact hG c h

theorem ands_eval (env : Sta) (c : Cond) (h : c.eval env = true) : ∀ d ∈ ands c, d.eval env = true := by
  induction c with
  | and a b iha ihb =>
    simp only [Cond.eval, Bool.and_eq_true] at h
    intro d hd
    simp only [ands, List.mem_append] at hd
    rcases hd with hd | hd
    · exact iha h.1 d hd
    · exact ihb h.2 d hd
  | tt => intro d hd; cases hd
  | _ => intro d hd; simp only [ands, List.mem_singleton] at hd; subst hd; exact h

theorem All.keep {env : Env} {h g : Heap} {w : Touch} {F : List Cond} (hF : All (env, h) F) (hs : Same w h g) (ws : Env) :
    All (env ++ ws, g) (keep env.length w F) := by
  intro c hc
  simp only [Ki.keep, List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hc
  obtain ⟨⟨d, hd, hcd⟩, h1, h2⟩ := hc
  rw [Cond.fits_eval env ws g c h1, Cond.clean_eval env hs c h2]; exact ands_eval _ d (hF d hd) c hcd

theorem All.again {env : Env} {h g : Heap} {w : Touch} {F : List Cond} (hF : All (env, h) (Ki.keep env.length w F)) (hs : Same w h g)
    (ws : Env) : All (env ++ ws, g) (Ki.keep env.length w F) := by
  intro c hc
  have h1 := hF c hc
  simp only [Ki.keep, List.mem_filter, Bool.and_eq_true] at hc
  rw [Cond.fits_eval env ws g c hc.2.1, Cond.clean_eval env hs c hc.2.2]; exact h1

theorem Cond.eq_eval (env : Sta) (a b : Term) : (Cond.eq a b).eval env = true ↔ a.eval env = b.eval env := by
  simp only [Cond.eq, Cond.eval, Bool.and_eq_true, decide_eq_true_eq]; omega

/-! ### Operations -/

theorem emod_le_self (x y : Int) (hx : 0 ≤ x) : x % y ≤ x := by
  have h1 : (x.tmod y).natAbs = x.natAbs % y.natAbs := Int.natAbs_tmod x y
  have h2 := Nat.mod_le x.natAbs y.natAbs
  rw [Int.tmod_eq_emod_of_nonneg hx] at h1
  omega

theorem has_iff (t : IntTy) (n : Int) : t.has n = true ↔ t.lo ≤ n ∧ n ≤ t.hi := by simp [IntTy.has]

theorem lo_le (t : IntTy) : t.lo ≤ 0 := by
  unfold IntTy.lo; have := t.halves; split <;> omega

theorem hi_ge (t : IntTy) : 0 ≤ t.hi := by
  unfold IntTy.hi; have := t.halves; split <;> omega

theorem wrap_id (t : IntTy) (n : Int) (h : t.lo ≤ n ∧ n ≤ t.hi) : t.wrap n = n := by
  have hh := t.halves
  unfold IntTy.lo IntTy.hi at h
  unfold IntTy.wrap
  cases hs : t.signed <;> simp only [hs, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] at h ⊢
  · exact Int.emod_eq_of_lt h.1 (by omega)
  · by_cases h0 : 0 ≤ n
    · rw [Int.emod_eq_of_lt h0 (by omega)]; split <;> omega
    · have : n % 2 ^ t.bits = n + 2 ^ t.bits := by
        have h9 := Int.add_emod_right n (2 ^ t.bits)
        rw [Int.emod_eq_of_lt (a := n + 2 ^ t.bits) (by omega) (by omega)] at h9
        exact h9.symm
      rw [this]; split <;> omega

theorem wrap_le (t : IntTy) (n : Int) (h : 0 ≤ n) : t.wrap n ≤ n := by
  have hh := t.halves
  have h1 := emod_le_self n (2 ^ t.bits) h
  unfold IntTy.wrap
  split <;> omega

theorem low_id (t : IntTy) (n : Int) (h : 0 ≤ n ∧ n ≤ t.hi) : (t.low n : Int) = n := by
  have hh := t.halves
  have : n < 2 ^ t.bits := by have h := h.2; unfold IntTy.hi at h; split at h <;> omega
  unfold IntTy.low
  rw [Int.emod_eq_of_lt h.1 this]; omega

theorem low_le (t : IntTy) (n : Int) (h : 0 ≤ n) : (t.low n : Int) ≤ n := by
  have hh := t.halves
  have h1 := emod_le_self n (2 ^ t.bits) h
  have h2 := Int.emod_nonneg n (show (2 : Int) ^ t.bits ≠ 0 by omega)
  unfold IntTy.low; omega

/-- For a number that is not below 0 the least power that bounds the type bounds it too. -/
theorem hi_pow (t : IntTy) : ∃ k : Nat, t.hi = 2 ^ k - 1 := by
  unfold IntTy.hi; split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem lt_pow {k n : Nat} (h : (n : Int) ≤ 2 ^ k - 1) : n < 2 ^ k := by
  have : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
  omega

theorem or_eval (env : Sta) (a b : Cond) : (Cond.or a b).eval env = true ↔ (a.eval env = true ∨ b.eval env = true) := by
  simp [Cond.eval]
theorem and_eval (env : Sta) (a b : Cond) : (Cond.and a b).eval env = true ↔ (a.eval env = true ∧ b.eval env = true) := by
  simp [Cond.eval]
theorem not_eval (env : Sta) (a : Cond) : (Cond.not a).eval env = true ↔ ¬ a.eval env = true := by simp [Cond.eval]
theorem le_eval (env : Sta) (a b : Term) : (Cond.le a b).eval env = true ↔ a.eval env ≤ b.eval env := by simp [Cond.eval]

theorem within_eval (env : Sta) (t : IntTy) (r : Term) : (within t r).eval env = true ↔ t.lo ≤ r.eval env ∧ r.eval env ≤ t.hi := by
  rw [within, and_eval, le_eval, le_eval]; rfl

theorem small_eval (env : Sta) (t : IntTy) (r : Term) : (small t r).eval env = true ↔ 0 ≤ r.eval env ∧ r.eval env ≤ t.hi := by
  rw [small, and_eval, le_eval, le_eval]; rfl

theorem wrapped_eval (env : Sta) (t : IntTy) (m r : Term) (h : r.eval env = t.wrap (m.eval env)) : (wrapped t m r).eval env = true := by
  have h1 := wrap_has t (m.eval env)
  have h2 := wrap_id t (m.eval env)
  have h3 := wrap_le t (m.eval env)
  simp only [wrapped, and_eval, or_eval, not_eval, within_eval, le_eval, Cond.eq_eval, Term.eval, h]
  refine ⟨h1, ?_, ?_⟩
  · by_cases hw : t.lo ≤ m.eval env ∧ m.eval env ≤ t.hi
    · exact .inr (h2 hw)
    · exact .inl hw
  · omega

theorem times_eval (env : Sta) (a b : Atom) (m : Term) (h : times a b = some m) :
    m.eval env = (a.eval env).toNum * (b.eval env).toNum := by
  unfold times at h
  split at h
  · injection h with h; subst h; simp only [Term.eval, Atom.num_eval]; rfl
  · injection h with h; subst h; simp only [Term.eval, Atom.num_eval]; exact Int.mul_comm _ _
  · cases h

theorem needs_sound (env : Sta) (op : Op) (t : IntTy) (a b : Atom) (x y : Int) (ha : a.eval env = .num x) (hb : b.eval env = .num y)
    (h : (needs op t a b).eval env = true) : op.fails t x y = false := by
  have na : a.num.eval env = x := by rw [Atom.num_eval, ha]; rfl
  have nb : b.num.eval env = y := by rw [Atom.num_eval, hb]; rfl
  have quot : ((if t.signed then Cond.or (.le (.lit 1) b.num) (.le b.num (.lit (-2))) else .le (.lit 1) b.num).eval env = true ∧
      t.lo ≤ x ∧ x ≤ t.hi) → (decide (y = 0) || !t.has (x.tdiv y)) = false := by
    intro ⟨hc, h1, h2⟩
    have hy : 1 ≤ y ∨ (t.signed = true ∧ y ≤ -2) := by
      split at hc
      · rename_i hs
        simp only [or_eval, le_eval, Term.eval, nb] at hc
        exact hc.imp id fun h => ⟨hs, h⟩
      · simp only [le_eval, Term.eval, nb] at hc; exact .inl hc
    rcases hy with hy | ⟨hs, hy⟩
    case inr =>
      have h3 : (x.tdiv y).natAbs ≤ x.natAbs / 2 := by
        rw [Int.natAbs_tdiv]; exact Nat.div_le_div_left (by omega) (by omega)
      have h4 := t.halves
      have : t.has (x.tdiv y) = true := by
        rw [has_iff]; unfold IntTy.lo IntTy.hi at *; simp only [hs, ite_true] at *; omega
      simp [this]; omega
    have h3 := Int.natAbs_tdiv_le_natAbs x y
    have h4 : 0 ≤ x → 0 ≤ x.tdiv y := fun hx => Int.tdiv_nonneg hx (by omega)
    have h5 : x ≤ 0 → x.tdiv y ≤ 0 := fun hx => by have := Int.tdiv_nonneg (a := -x) (b := y) (by omega) (by omega); rw [Int.neg_tdiv] at this; omega
    have h6 := lo_le t
    have h7 := hi_ge t
    have : t.has (x.tdiv y) = true := (has_iff _ _).2 (by omega)
    simp [this]; omega
  cases op <;> simp only [Op.fails]
  case add => simp only [needs, within_eval, Term.eval, na, nb] at h; rw [(has_iff _ _).2 h]; rfl
  case sub => simp only [needs, within_eval, Term.eval, na, nb] at h; rw [(has_iff _ _).2 h]; rfl
  case mul =>
    simp only [needs] at h
    split at h
    · rename_i m hm
      rw [within_eval, times_eval env a b m hm, ha, hb] at h
      have h : t.has (x * y) = true := (has_iff _ _).2 h
      rw [h]; rfl
    · simp [Cond.eval] at h
  case div => simp only [needs, and_eval, within_eval, na] at h; exact quot h
  case mod => simp only [needs, and_eval, within_eval, na] at h; exact quot h

theorem upto_sound (env : Sta) (F : List Cond) (a b : Atom) (x y A B : Int) (ha : a.eval env = .num x) (hb : b.eval env = .num y)
    (h : upto F a b A B = true) (hF : ∀ c ∈ F, c.eval env = true) : (0 ≤ x ∧ x ≤ A) ∧ 0 ≤ y ∧ y ≤ B := by
  have := entails_sound env _ _ h hF
  simpa only [and_eval, le_eval, Term.eval, Atom.num_eval, ha, hb, Val.toNum] using this

theorem needless_sound (env : Sta) (F : List Cond) (op : Op) (t : IntTy) (a b : Atom) (x y : Int) (ha : a.eval env = .num x)
    (hb : b.eval env = .num y) (h : needless F op t a b = true) (hF : ∀ c ∈ F, c.eval env = true) : op.fails t x y = false := by
  simp only [needless, Bool.or_eq_true] at h
  rcases h with h | h
  · exact needs_sound env op t a b x y ha hb (entails_sound env _ _ h hF)
  · simp only [product, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hop, _⟩, A, _, hp, hk⟩ := h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := upto_sound env F a b x y A _ ha hb hk hF
    subst hop
    have h5 : x * y ≤ A * (t.hi / A) := Int.mul_le_mul h2 h4 h3 (by omega)
    have h6 : A * (t.hi / A) ≤ t.hi := Int.mul_ediv_self_le (by omega)
    have h7 : 0 ≤ x * y := Int.mul_nonneg h1 h3
    have h8 := lo_le t
    have : t.has (x * y) = true := (has_iff _ _).2 (by omega)
    simp only [Op.fails, this]; rfl

theorem two_pow_pos (k : Nat) : (0 : Int) < 2 ^ k := Int.pow_pos (by omega)

theorem div_bounds (x d : Int) (hd : 0 < d) : d * (x / d) ≤ x ∧ x ≤ d * (x / d) + (d - 1) := by
  have h1 := Int.mul_ediv_add_emod x d
  have h2 := Int.emod_nonneg x (show d ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos x hd
  omega

theorem bits_sound (t : IntTy) (x y : Int) (hx : 0 ≤ x ∧ x ≤ t.hi) (hy : 0 ≤ y ∧ y ≤ t.hi) (n : Nat)
    (hn : n ≤ t.low x + t.low y) (hk : ∀ k, t.low x < 2 ^ k → t.low y < 2 ^ k → n < 2 ^ k) :
    0 ≤ t.wrap n ∧ t.wrap n ≤ x + y := by
  have h1 := low_id t x hx
  have h2 := low_id t y hy
  obtain ⟨k, h⟩ := hi_pow t
  have h3 := hk k (lt_pow (by omega)) (lt_pow (by omega))
  have h4 : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
  have := lo_le t
  rw [wrap_id t n (by omega)]; omega

theorem xor_le_add {a b : Nat} : a ^^^ b ≤ a + b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases h : a = 0
    · simp [h]
    · have h1 := @ih (a / 2) (by omega) (b / 2)
      rw [← Nat.xor_div_two] at h1
      have h2 := @Nat.xor_mod_two_eq_one a b
      omega

theorem typed_as (env : Sta) (t : Option IntTy) (r : Term) (v : Val) (h : r.eval env = (v.as t).toNum) : (typed t r).eval env = true := by
  cases t with
  | none => rfl
  | some t => simp only [typed, within_eval, h, Val.as, Val.toNum]; exact wrap_has t _

theorem gives_sound (env : Sta) (op : Op) (t : IntTy) (a b : Atom) (r : Term) (x y : Int) (ha : a.eval env = .num x)
    (hb : b.eval env = .num y) (hf : op.fails t x y = false) (hr : r.eval env = op.run t x y) :
    (gives op t a b r).eval env = true := by
  have na : a.num.eval env = x := by rw [Atom.num_eval, ha]; rfl
  have nb : b.num.eval env = y := by rw [Atom.num_eval, hb]; rfl
  have lit : ∀ k, b = .lit k → k = y := by intro k hk; subst hk; simpa [Atom.eval] using hb
  have prod : ∀ m, times a b = some m → m.eval env = x * y := by intro m hm; rw [times_eval env a b m hm, ha, hb]; rfl
  cases op <;> simp only [Op.fails, Op.run, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_false] at hf hr
  case add =>
    simp only [gives, and_eval, within_eval, Cond.eq_eval, Term.eval, na, nb, hr]; exact ⟨(has_iff _ _).1 hf, trivial⟩
  case sub =>
    simp only [gives, and_eval, within_eval, Cond.eq_eval, Term.eval, na, nb, hr]; exact ⟨(has_iff _ _).1 hf, trivial⟩
  case mul =>
    simp only [gives, and_eval, within_eval, hr]
    refine ⟨(has_iff _ _).1 hf, ?_⟩
    split
    · rename_i m hm; rw [Cond.eq_eval, hr, prod m hm]
    · rfl
  case div =>
    simp only [gives, and_eval, within_eval, hr]
    refine ⟨(has_iff _ _).1 hf.2, ?_⟩
    split
    · rename_i d
      have := lit d rfl; subst this
      split
      · rename_i hd
        by_cases hx : 0 ≤ x
        · have h1 := div_bounds x d hd
          rw [← Int.tdiv_eq_ediv_of_nonneg hx] at h1
          simp only [or_eval, and_eval, le_eval, Term.eval, na, hr]; omega
        · simp only [or_eval, le_eval, Term.eval, na]; omega
      · rfl
    · by_cases hx : 0 ≤ x ∧ 0 ≤ y
      · have h1 := Int.tdiv_nonneg hx.1 hx.2
        have h2 := Int.natAbs_tdiv_le_natAbs x y
        simp only [or_eval, and_eval, le_eval, Term.eval, na, hr]; omega
      · simp only [or_eval, not_eval, and_eval, le_eval, Term.eval, na, nb]; exact .inl hx
  case mod =>
    have h1 : 0 ≤ x → 0 ≤ x.tmod y ∧ x.tmod y ≤ x := by
      intro hx
      rw [Int.tmod_eq_emod_of_nonneg hx]
      exact ⟨Int.emod_nonneg _ hf.1, emod_le_self _ _ hx⟩
    have h2 : x ≤ 0 → x ≤ x.tmod y ∧ x.tmod y ≤ 0 := by
      intro hx
      have h3 : (-x).tmod y = -x.tmod y := Int.neg_tmod x y
      rw [Int.tmod_eq_emod_of_nonneg (by omega)] at h3
      have h4 := Int.emod_nonneg (-x) hf.1
      have h5 := emod_le_self (-x) y (by omega)
      omega
    have h3 : 0 < y → x.tmod y < y ∧ -y < x.tmod y := fun hy => ⟨Int.tmod_lt_of_pos x hy, Int.lt_tmod_of_pos x hy⟩
    simp only [gives, or_eval, and_eval, le_eval, Term.eval, na, nb, hr]; omega
  case wadd => exact wrapped_eval env t _ r (by simp only [Term.eval, na, nb, hr])
  case wsub => exact wrapped_eval env t _ r (by simp only [Term.eval, na, nb, hr])
  case wmul =>
    simp only [gives]
    split
    · rename_i m hm; exact wrapped_eval env t _ r (by rw [prod m hm, hr])
    · rw [within_eval, hr]; exact wrap_has t _
  case shl =>
    simp only [gives]
    split
    · rename_i k
      have := lit k rfl; subst this
      exact wrapped_eval env t _ r (by simp only [Term.eval, na, hr, Int.mul_comm])
    · rw [within_eval, hr]; exact wrap_has t _
  case shr =>
    simp only [gives]
    split
    · rename_i k
      have := lit k rfl; subst this
      have := div_bounds x (2 ^ t.count k) (two_pow_pos _)
      simp only [and_eval, le_eval, Term.eval, na, hr]; exact this
    · have hp := two_pow_pos (t.count y)
      have h0 := div_bounds x (2 ^ t.count y) hp
      generalize hq : x / 2 ^ t.count y = q at h0 hr
      generalize (2 : Int) ^ t.count y = p at h0 hp hq
      have h1 : 0 ≤ x → 0 ≤ q ∧ q ≤ x := by
        intro hx
        subst hq
        exact ⟨Int.ediv_nonneg hx (by omega), Int.ediv_le_self _ hx⟩
      have h2 : x ≤ -1 → x ≤ q ∧ q ≤ -1 := by
        intro hx
        have h3 : q < 0 := by subst hq; exact Int.ediv_neg_of_neg_of_pos (by omega) hp
        have h4 : (p - 1) * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        have h5 : (p - 1) * (q + 1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        rw [Int.mul_add, Int.sub_mul] at h5
        omega
      simp only [or_eval, and_eval, le_eval, Term.eval, na, hr]; omega
  case band =>
    have hw := wrap_has t ((t.low x &&& t.low y : Nat) : Int)
    have h0 := lo_le t
    have left : 0 ≤ x ∧ x ≤ t.hi → 0 ≤ t.wrap ((t.low x &&& t.low y : Nat) : Int) ∧ t.wrap ((t.low x &&& t.low y : Nat) : Int) ≤ x := by
      intro hx
      have h1 := low_id t x hx
      have h2 := @Nat.and_le_left (t.low x) (t.low y)
      rw [wrap_id t _ (by omega)]; omega
    have right : 0 ≤ y ∧ y ≤ t.hi → 0 ≤ t.wrap ((t.low x &&& t.low y : Nat) : Int) ∧ t.wrap ((t.low x &&& t.low y : Nat) : Int) ≤ y := by
      intro hy
      have h1 := low_id t y hy
      have h2 := @Nat.and_le_right (t.low x) (t.low y)
      rw [wrap_id t _ (by omega)]; omega
    simp only [gives, and_eval, or_eval, not_eval, within_eval, small_eval, le_eval, Term.eval, na, nb, hr]
    exact ⟨hw, Decidable.or_iff_not_imp_left.2 (fun h => left (Decidable.not_not.1 h)), Decidable.or_iff_not_imp_left.2 (fun h => right (Decidable.not_not.1 h))⟩
  case bor =>
    simp only [gives, and_eval, or_eval, not_eval, within_eval, small_eval, le_eval, Term.eval, na, nb, hr]
    refine ⟨wrap_has t _, Decidable.or_iff_not_imp_left.2 (fun h => ?_)⟩
    have h := Decidable.not_not.1 h
    exact bits_sound t x y h.1 h.2 _ Nat.or_le_add (fun k h1 h2 => Nat.or_lt_two_pow h1 h2)
  case bxor =>
    simp only [gives, and_eval, or_eval, not_eval, within_eval, small_eval, le_eval, Term.eval, na, nb, hr]
    refine ⟨wrap_has t _, Decidable.or_iff_not_imp_left.2 (fun h => ?_)⟩
    have h := Decidable.not_not.1 h
    exact bits_sound t x y h.1 h.2 _ xor_le_add (fun k h1 h2 => Nat.xor_lt_two_pow h1 h2)

theorem guard_eval (env : Sta) (b : Bool) (c : Cond) (h : b = true → c.eval env = true) : (guard b c).eval env = true := by
  cases b
  · rfl
  · exact h rfl

theorem checked_fun {P : Prog} {d : Fun} (hP : checkProg P = true) (hd : d ∈ P) : checkFun P d = true := by
  simp only [checkProg, List.all_map, List.all_eq_true] at hP
  have := hP d hd
  exact this

/-! ### What is written -/

/-- A run that ends with a memory leaves all of it as it was but what w names. -/
def Frame (w : Touch) (h : Heap) : Res → Prop
  | .val _ g | .recur _ g => Same w h g
  | _ => True

theorem frames (W : World) (P : Prog) (hP : checkProg P = true) (f : Nat) :
    (∀ e env h, Frame (writes P e) h (eval W P f env h e)) ∧
      (∀ body env h vs, Frame (writes P body) h (evalLoop W P f env h vs body)) := by
  induction f with
  | zero => exact ⟨fun _ _ _ => by simp only [eval]; trivial, fun _ _ _ _ => by simp only [evalLoop]; trivial⟩
  | succ f ih =>
    obtain ⟨ie, il⟩ := ih
    constructor
    · intro e env h
      cases e with
      | set t k chk a i v =>
        simp only [eval, failed]; repeat' split
        all_goals first | trivial | (rename_i hi _; exact Same.cell (env, h) h k _ i _ _ hi)
      | store t k a v =>
        simp only [eval]; repeat' split
        all_goals first | trivial | exact Same.write h k _ _ _
      | new k n v =>
        simp only [eval]; repeat' split
        all_goals first | trivial | exact Same.make h k _
      | other k w t args =>
        simp only [eval]; repeat' split
        all_goals first | trivial | exact Same.only h _ w
      | ite c a b =>
        simp only [eval, writes]; split
        · have := ie a env h; revert this; cases eval W P f env h a <;> intro this <;> first | trivial | exact this.left
        · have := ie b env h; revert this; cases eval W P f env h b <;> intro this <;> first | trivial | exact this.right
      | bind x says b =>
        have h1 := ie x env h
        simp only [eval, writes]
        cases hr : eval W P f env h x with
        | val v g =>
          rw [hr] at h1
          have h2 := ie b (env ++ [v]) g
          simp only
          revert h2; cases eval W P f (env ++ [v]) g b <;> intro h2 <;> first | trivial | exact (Same.left h1).trans (Same.right h2)
        | _ => trivial
      | loop inits inv _ b => simp only [eval, writes]; exact il b env h _
      | call chk g args =>
        simp only [eval, writes]
        cases hg : P[g]? with
        | none => trivial
        | some d =>
          simp only
          split
          · split
            · have h1 := ie d.body (args.map (Atom.eval (env, h))) h
              have h2 := checked_fun hP (List.mem_of_getElem? hg)
              simp only [checkFun, Bool.and_eq_true] at h2
              revert h1; cases eval W P f (args.map (Atom.eval (env, h))) h d.body <;> intro h1 <;> first | trivial | exact h1.sub h2.1
            · unfold failed; split <;> trivial
          · trivial
      | _ =>
        simp only [eval, failed] <;> (repeat' split) <;> first | trivial | exact Same.refl _ _
    · intro b env h vs
      have h1 := ie b (env ++ vs) h
      simp only [evalLoop]
      cases hr : eval W P f (env ++ vs) h b with
      | recur ws g =>
        rw [hr] at h1
        simp only
        split
        · have h2 := il b env g ws
          revert h2; cases evalLoop W P f env g ws b <;> intro h2 <;> first | trivial | exact h1.trans h2
        · trivial
      | val v g => rw [hr] at h1; exact h1
      | _ => trivial

/-! ### Runs -/

/-- A run may end so, in an environment env, where post and loop are asked for. -/
def Fine (env : Env) (post : Post) (loop : Loop) : Res → Prop
  | .val v g => ∀ k q, post = some (k, q) → q.eval (env.take k ++ [v], g) = true
  | .recur vs g => ∃ b m inv, loop = some (b, m, inv) ∧ vs.length = m ∧ inv.eval (env.take b ++ vs, g) = true
  | .wrong => False
  | _ => True

/-- What `check` says of every run of depth f. -/
def Runs (W : World) (P : Prog) (f : Nat) : Prop :=
  ∀ (e : Exp) (env : Env) (h : Heap) (F : List Cond) (post : Post) (loop : Loop), All (env, h) F →
    (∀ k q, post = some (k, q) → k ≤ env.length) → (∀ b m inv, loop = some (b, m, inv) → b ≤ env.length) →
    check P env.length F post loop e = true →
    Fine env post loop (eval W P f env h e) ∧
      ∀ v h', eval W P f env h e = .val v h' → (fact P env.length e).eval (env ++ [v], h') = true

/-- The same of the rounds of a loop. -/
def Rounds (W : World) (P : Prog) (f : Nat) : Prop :=
  ∀ (body : Exp) (env : Env) (h : Heap) (vs : List Val) (F : List Cond) (post : Post) (inv : Cond),
    All (env, h) (keep env.length (writes P body) F) →
    (∀ k q, post = some (k, q) → k ≤ env.length) → inv.eval (env ++ vs, h) = true →
    check P (env.length + vs.length) (inv :: keep env.length (writes P body) F) post (some (env.length, vs.length, inv)) body = true →
    Fine env post none (evalLoop W P f env h vs body)

theorem write_else (h : Heap) (k l i m l' j : Nat) (v : Val) (hn : ¬ (m = k ∧ j = i)) : (h.write k l i v).mem m l' j = h.mem m l' j := by
  have : ¬ (m = k ∧ l' = l ∧ j = i) := fun ⟨a, _, b⟩ => hn ⟨a, b⟩
  simp only [Heap.write, this, ite_false]

theorem Term.beside_eval (env : Env) (h : Heap) (F : List Cond) (hF : All (env, h) F) (k l : Nat) (i : Atom) (v : Val) (n : Int)
    (hi : i.eval (env, h) = .num n) (hn : 0 ≤ n) (t : Term) (ht : t.beside F k i = true) :
    t.eval (env, h.write k l n.toNat v) = t.eval (env, h) := by
  induction t with
  | lit _ => rfl
  | val _ => rfl
  | len _ => rfl
  | mem t m a j ih =>
    have ha : a.eval (env, h.write k l n.toNat v) = a.eval (env, h) := by cases a <;> rfl
    simp only [Term.beside, Bool.or_eq_true, Bool.and_eq_true] at ht
    rcases ht with ⟨h1, h2⟩ | h1
    · have hm : m ≠ k := by simpa using h1
      have hj : j.eval (env, h.write k l n.toNat v) = j.eval (env, h) := by cases j <;> first | rfl | cases h2
      simp only [Term.eval, ha, hj, write_else h k l n.toNat m _ _ v (fun e => hm e.1)]
    · cases j with
      | lit j =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have := entails_sound (env, h) _ _ h1.2 hF
        simp only [or_eval, le_eval, Term.eval, Atom.num_eval, hi, Val.toNum] at this
        have hne : ¬ j.toNat = n.toNat := by omega
        simp only [Term.eval, ha, write_else h k l n.toNat m _ _ v (fun e => hne e.2)]
      | _ => cases h1
  | add a b iha ihb => simp only [Term.beside, Bool.and_eq_true] at ht; simp only [Term.eval, iha ht.1, ihb ht.2]
  | sub a b iha ihb => simp only [Term.beside, Bool.and_eq_true] at ht; simp only [Term.eval, iha ht.1, ihb ht.2]
  | mul m a ih => simp only [Term.beside] at ht; simp only [Term.eval, ih ht]

theorem Cond.beside_eval (env : Env) (h : Heap) (F : List Cond) (hF : All (env, h) F) (k l : Nat) (i : Atom) (v : Val) (n : Int)
    (hi : i.eval (env, h) = .num n) (hn : 0 ≤ n) (c : Cond) (hc : c.beside F k i = true) :
    c.eval (env, h.write k l n.toNat v) = c.eval (env, h) := by
  have ht := Term.beside_eval env h F hF k l i v n hi hn
  induction c with
  | tt => rfl
  | ff => rfl
  | le a b => simp only [Cond.beside, Bool.and_eq_true] at hc; simp only [Cond.eval, ht _ hc.1, ht _ hc.2]
  | and a b iha ihb => simp only [Cond.beside, Bool.and_eq_true] at hc; simp only [Cond.eval, iha hc.1, ihb hc.2]
  | or a b iha ihb => simp only [Cond.beside, Bool.and_eq_true] at hc; simp only [Cond.eval, iha hc.1, ihb hc.2]
  | not a ih => simp only [Cond.beside] at hc; simp only [Cond.eval, ih hc]

theorem besides_sound (W : World) (P : Prog) (f : Nat) (env : Env) (h g : Heap) (F : List Cond) (e : Exp) (v : Val)
    (hF : All (env, h) F) (hr : eval W P f env h e = .val v g) : All (env ++ [v], g) (besides env.length F e) := by
  intro c hc
  cases f with
  | zero => simp [eval] at hr
  | succ f =>
  unfold besides at hc
  split at hc
  · rename_i t k chk a i x
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hc
    obtain ⟨⟨d, hd, hcd⟩, ⟨_, h1⟩, h2⟩ := hc
    have hold := ands_eval _ d (hF d hd) c hcd
    rw [Cond.fits_eval env [v] g c h1]
    simp only [eval] at hr
    cases ha : a.eval (env, h) with
    | arr l n =>
      cases hi : (Atom.var i).eval (env, h) with
      | num j =>
        simp only [ha, hi] at hr
        split at hr
        · rename_i hx
          injection hr with _ hg
          rw [← hg, Cond.beside_eval env h F hF k l (.var i) _ j hi hx.1 c h2]; exact hold
        · unfold failed at hr; split at hr <;> cases hr
      | _ => simp [ha, hi] at hr
    | _ => simp [ha] at hr
  · rename_i t chk a b
    split at hc
    · cases hc
    · dsimp only at hc
      split at hc
      · rename_i hu
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
        simp only [List.mem_singleton] at hc
        subst hc
        simp only [eval] at hr
        cases ha : a.eval (env, h) with
        | num x =>
          cases hb : b.eval (env, h) with
          | num y =>
            obtain ⟨⟨h1, h2⟩, h3, h4⟩ := upto_sound (env, h) F a b x y _ _ ha hb hu.2 hF
            simp only [ha, hb] at hr
            split at hr
            · unfold failed at hr; split at hr <;> cases hr
            · injection hr with hv _
              rw [← hv]
              simp only [le_eval, Term.eval, look_new, Val.toNum, Op.run]
              exact Int.mul_le_mul h2 h4 h3 (by omega)
          | _ => simp [ha, hb] at hr
        | _ => simp [ha] at hr
      · cases hc
  · cases hc

theorem post_fine {P : Prog} {env : Env} {h g : Heap} {F : List Cond} {post : Post} {e : Exp} {v : Val} (hF : All (env, h) F)
    (hs : Same (writes P e) h g) (hp : ∀ k q, post = some (k, q) → k ≤ env.length) (hc : postOk P env.length F post e = true)
    (hv : (fact P env.length e).eval (env ++ [v], g) = true) (hm : All (env ++ [v], g) (besides env.length F e)) :
    ∀ k q, post = some (k, q) → q.eval (env.take k ++ [v], g) = true := by
  intro k q hk
  subst hk
  have hle := hp k q rfl
  simp only [postOk] at hc
  have := entails_sound (env ++ [v], g) _ _ hc (All.cons hv (hm.append (hF.keep hs [v])))
  rw [Cond.inst_eval _ _ _ _ (by simp; omega)] at this
  simpa [under, Atom.eval, look_new, List.take_append_of_le_length hle] using this

theorem wrap_wrap (t : IntTy) (n : Int) : t.wrap (t.wrap n) = t.wrap n := wrap_id t _ (wrap_has t n)

theorem write_same (h : Heap) (k l i : Nat) (v : Val) : (h.write k l i v).mem k l i = v := by simp [Heap.write]

theorem dead_sound (W : World) (P : Prog) (f : Nat) : ∀ (e : Exp) (env : Env) (h : Heap) (v : Val) (g : Heap), e.dead = true →
    eval W P f env h e ≠ .val v g := by
  induction f with
  | zero => intro e env h v g _; simp only [eval]; exact Res.noConfusion
  | succ f ih =>
    intro e env h v g hd
    cases e with
    | halt => simp only [eval]; exact Res.noConfusion
    | recur args => simp only [eval]; exact Res.noConfusion
    | ite c a b =>
      simp only [Exp.dead, Bool.and_eq_true] at hd
      simp only [eval]; split
      · exact ih a env h v g hd.1
      · exact ih b env h v g hd.2
    | bind x says b =>
      simp only [Exp.dead, Bool.or_eq_true] at hd
      simp only [eval]
      cases hr : eval W P f env h x with
      | val w k =>
        rcases hd with hd | hd
        · exact absurd hr (ih x env h w k hd)
        · exact ih b (env ++ [w]) k v g hd
      | _ => exact Res.noConfusion
    | _ => simp [Exp.dead] at hd

theorem runs_step (W : World) (P : Prog) (hP : checkProg P = true) (f : Nat) (ih : Runs W P f) (il : Rounds W P f) : Runs W P (f + 1) := by
  intro e env h F post loop hF hp hl hc
  -- an expression that ends in a value of which `fact` holds
  have value : ∀ (v : Val) (h' : Heap), postOk P env.length F post e = true →
      (fact P env.length e).eval (env ++ [v], h') = true → eval W P (f + 1) env h e = .val v h' →
      Fine env post loop (eval W P (f + 1) env h e) ∧
        ∀ w k, eval W P (f + 1) env h e = .val w k → (fact P env.length e).eval (env ++ [w], k) = true := by
    intro v h' hq hv he
    rw [he]
    have hs := (frames W P hP (f + 1)).1 e env h
    rw [he] at hs
    refine ⟨post_fine hF hs hp hq hv (besides_sound W P (f + 1) env h h' F e v hF he), ?_⟩
    intro w k hw; injection hw with hw hk; subst hw; subst hk; exact hv
  have other : ∀ r : Res, eval W P (f + 1) env h e = r → Fine env post loop r → (∀ v h', r ≠ .val v h') →
      Fine env post loop (eval W P (f + 1) env h e) ∧
        ∀ w k, eval W P (f + 1) env h e = .val w k → (fact P env.length e).eval (env ++ [w], k) = true := by
    intro r he hr hn
    rw [he]; exact ⟨hr, fun w k hw => absurd hw (hn w k)⟩
  cases e with
  | atom a =>
    refine value (a.eval (env, h)) h hc ?_ (by simp only [eval])
    apply guard_eval; intro hb
    simp only [Cond.eval, Bool.and_eq_true, Cond.eq_eval, Term.eval, look_new, Atom.num_eval, Atom.len_eval,
      Atom.fits_eval env _ h _ a hb, and_self]
  | unit => exact value .unit h hc rfl (by simp only [eval])
  | halt => exact other .stop (by simp only [eval]) trivial (by simp)
  | test c =>
    refine value (.num (if c.eval (env, h) then 1 else 0)) h hc ?_ (by simp only [eval])
    apply guard_eval; intro hb
    simp only [or_eval, and_eval, not_eval, Cond.eq_eval, Term.eval, look_new, Cond.fits_eval env _ h c hb, Val.toNum]
    cases c.eval (env, h) <;> simp
  | arith op t chk a b =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true] at hc
    cases ha : a.eval (env, h) with
    | num x =>
      cases hb : b.eval (env, h) with
      | num y =>
        cases hx : op.fails t x y with
        | false =>
          refine value (.num (op.run t x y)) h hc.2 ?_ (by simp [eval, ha, hb, hx])
          apply guard_eval; intro hbl
          simp only [Bool.and_eq_true] at hbl
          exact gives_sound _ op t a b _ x y (by rw [Atom.fits_eval env _ h _ a hbl.1, ha]) (by rw [Atom.fits_eval env _ h _ b hbl.2, hb]) hx
            (by simp only [Term.eval, look_new, Val.toNum])
        | true =>
          rcases hc.1 with hk | hk
          · exact other .stop (by simp [eval, ha, hb, hx, failed, hk]) trivial (by simp)
          · have := needless_sound (env, h) F op t a b x y ha hb hk hF
            rw [this] at hx; cases hx
      | _ => exact other .stuck (by simp [eval, ha, hb]) trivial (by simp)
    | _ => exact other .stuck (by simp [eval, ha]) trivial (by simp)
  | cast t chk a =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true] at hc
    cases ha : a.eval (env, h) with
    | num x =>
      cases hx : t.has x with
      | true =>
        refine value (.num x) h hc.2 ?_ (by simp [eval, ha, hx])
        apply guard_eval; intro hb
        simp only [and_eval, within_eval, Cond.eq_eval, Term.eval, look_new, Atom.num_eval, Atom.fits_eval env _ h _ a hb, ha, Val.toNum]
        exact ⟨(has_iff _ _).1 hx, trivial⟩
      | false =>
        rcases hc.1 with hk | hk
        · exact other .stop (by simp [eval, ha, hx, failed, hk]) trivial (by simp)
        · have := entails_sound (env, h) _ _ hk hF
          rw [within_eval, Atom.num_eval, ha] at this
          rw [(has_iff t x).2 this] at hx; cases hx
    | _ => exact other .stuck (by simp [eval, ha]) trivial (by simp)
  | wrap t a =>
    cases ha : a.eval (env, h) with
    | num x =>
      refine value (.num (t.wrap x)) h hc ?_ (by simp [eval, ha])
      apply guard_eval; intro hb
      exact wrapped_eval _ t _ _ (by simp only [Term.eval, look_new, Atom.num_eval, Atom.fits_eval env _ h _ a hb, ha, Val.toNum])
    | _ => exact other .stuck (by simp [eval, ha]) trivial (by simp)
  | len a =>
    cases ha : a.eval (env, h) with
    | arr l n =>
      refine value (.num n.val) h hc ?_ (by simp [eval, ha])
      apply guard_eval; intro hb
      simp only [Cond.eq_eval, Term.eval, look_new, Atom.len_eval, Atom.fits_eval env _ h _ a hb, ha, Val.toNum, Val.toLen]
    | _ => exact other .stuck (by simp [eval, ha]) trivial (by simp)
  | get t k chk a i =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true] at hc
    cases ha : a.eval (env, h) with
    | arr l n =>
      cases hi : i.eval (env, h) with
      | num j =>
        by_cases hx : 0 ≤ j ∧ j < n.val
        · refine value ((h.mem k l j.toNat).as t) h hc.2 ?_ (by simp [eval, ha, hi, hx])
          cases t with
          | none => rfl
          | some t =>
            simp only [fact, and_eval]
            refine ⟨typed_as _ (some t) _ (h.mem k l j.toNat) (by simp only [Term.eval, look_new]), ?_⟩
            apply guard_eval; intro hb
            simp only [Bool.and_eq_true] at hb
            simp only [Cond.eq_eval, Term.eval, look_new, Atom.num_eval, Atom.fits_eval env _ h _ a hb.1, Atom.fits_eval env _ h _ i hb.2,
              ha, hi, Val.toNum, Val.toLoc, Val.as]
        · rcases hc.1 with hk | hk
          · exact other .stop (by simp only [eval, ha, hi, hx, ite_false, failed, hk, ite_true]) trivial (by simp)
          · have := entails_sound (env, h) _ _ hk hF
            simp only [inside, and_eval, le_eval, Term.eval, Atom.num_eval, Atom.len_eval, ha, hi, Val.toNum, Val.toLen] at this
            omega
      | _ => exact other .stuck (by simp [eval, ha, hi]) trivial (by simp)
    | _ => exact other .stuck (by simp [eval, ha]) trivial (by simp)
  | set t k chk a i v =>
    simp only [check, Bool.and_eq_true, Bool.or_eq_true] at hc
    cases ha : a.eval (env, h) with
    | arr l n =>
      cases hi : i.eval (env, h) with
      | num j =>
        by_cases hx : 0 ≤ j ∧ j < n.val
        · refine value .unit (h.write k l j.toNat ((v.eval (env, h)).as t)) hc.2 ?_ (by simp [eval, ha, hi, hx])
          cases t with
          | none => rfl
          | some t =>
            apply guard_eval; intro hb
            simp only [Bool.and_eq_true] at hb
            apply wrapped_eval
            simp only [Term.eval, Atom.num_eval, Atom.fits_eval env _ h _ a hb.1.1, Atom.fits_eval env _ h _ i hb.1.2,
              Atom.fits_eval env _ h _ v hb.2, ha, hi, Val.toNum, Val.toLoc, write_same, Val.as, wrap_wrap]
        · rcases hc.1 with hk | hk
          · exact other .stop (by simp only [eval, ha, hi, hx, ite_false, failed, hk, ite_true]) trivial (by simp)
          · have := entails_sound (env, h) _ _ hk hF
            simp only [inside, and_eval, le_eval, Term.eval, Atom.num_eval, Atom.len_eval, ha, hi, Val.toNum, Val.toLen] at this
            omega
      | _ => exact other .stuck (by simp [eval, ha, hi]) trivial (by simp)
    | _ => exact other .stuck (by simp [eval, ha]) trivial (by simp)
  | load t k a =>
    cases ha : a.eval (env, h) with
    | ptr l =>
      refine value ((h.mem k l 0).as (some t)) h hc ?_ (by simp [eval, ha])
      simp only [fact, and_eval]
      refine ⟨typed_as _ (some t) _ (h.mem k l 0) (by simp only [Term.eval, look_new]), ?_⟩
      apply guard_eval; intro hb
      simp only [Cond.eq_eval, Term.eval, look_new, Atom.fits_eval env _ h _ a hb, ha, Val.toNum, Val.toLoc, Val.as, Int.toNat_zero]
    | _ => exact other .stuck (by simp [eval, ha]) trivial (by simp)
  | store t k a v =>
    cases ha : a.eval (env, h) with
    | ptr l =>
      refine value .unit (h.write k l 0 ((v.eval (env, h)).as (some t))) hc ?_ (by simp [eval, ha])
      apply guard_eval; intro hb
      simp only [Bool.and_eq_true] at hb
      apply wrapped_eval
      simp only [Term.eval, Atom.num_eval, Atom.fits_eval env _ h _ a hb.1, Atom.fits_eval env _ h _ v hb.2, ha, Val.toNum, Val.toLoc,
        Int.toNat_zero, write_same, Val.as, wrap_wrap]
    | _ => exact other .stuck (by simp [eval, ha]) trivial (by simp)
  | new kd k v =>
    cases hk : k.eval (env, h) with
    | num n =>
      by_cases hn : 0 ≤ n ∧ n ≤ maxLen
      · refine value (.arr h.next ⟨n.toNat, by omega⟩) (h.make kd (v.eval (env, h))) hc ?_ (by simp only [eval, hk, hn, and_self, dite_true])
        apply guard_eval; intro hb
        simp only [Cond.eq_eval, Term.eval, look_new, Atom.num_eval, Atom.fits_eval env _ h _ k hb, hk, Val.toNum, Val.toLen]; omega
      · exact other .stop (by simp only [eval, hk, hn, dite_false]) trivial (by simp)
    | _ => exact other .stuck (by simp [eval, hk]) trivial (by simp)
  | other k w t args =>
    cases hw : W k (args.map (Atom.eval (env, h))) h with
    | none => exact other .stop (by simp only [eval, hw]) trivial (by simp)
    | some p => exact value (p.1.as t) (h.only w p.2) hc (typed_as _ t _ p.1 (by simp only [Term.eval, look_new])) (by simp only [eval, hw])
  | ite c a b =>
    simp only [check, Bool.and_eq_true] at hc
    cases hx : c.eval (env, h) with
    | true =>
      have hf := (frames W P hP f).1 a env h
      have := ih a env h (c :: F) post loop (All.cons hx hF) hp hl hc.1
      simp only [eval, hx, ite_true]
      refine ⟨this.1, fun v h' hv => ?_⟩
      rw [hv] at hf
      apply guard_eval; intro hb
      simp only [Bool.and_eq_true] at hb
      simp only [Cond.eval, Cond.fits_eval env _ h' c hb.1, Cond.clean_eval env (Same.left hf) c hb.2, hx, this.2 v h' hv, Bool.and_self, Bool.true_or]
    | false =>
      have hf := (frames W P hP f).1 b env h
      have := ih b env h (.not c :: F) post loop (All.cons (by simp [Cond.eval, hx]) hF) hp hl hc.2
      simp only [eval, hx, Bool.false_eq_true, ite_false]
      refine ⟨this.1, fun v h' hv => ?_⟩
      rw [hv] at hf
      apply guard_eval; intro hb
      simp only [Bool.and_eq_true] at hb
      simp only [Cond.eval, Cond.fits_eval env _ h' c hb.1, Cond.clean_eval env (Same.right hf) c hb.2, hx, this.2 v h' hv, Bool.not_false, Bool.and_self, Bool.or_true]
  | bind x says body =>
    simp only [check, Bool.and_eq_true] at hc
    have hx := ih x env h F (some (env.length, says)) none hF (by intro k q hk; injection hk with hk; injection hk with hk; omega) (by simp) hc.1
    refine ⟨?_, fun v h' hv => by
      simp only [fact]; split
      · rename_i hd
        exact absurd hv (dead_sound W P (f + 1) (.bind x says body) env h v h' (by simpa [Exp.dead] using hd))
      · rfl⟩
    cases hr : eval W P f env h x with
    | val v h' =>
      have hsame := (frames W P hP f).1 x env h
      rw [hr] at hsame
      have hs : says.eval (env ++ [v], h') = true := by
        have := hx.1; rw [hr] at this
        have := this env.length says rfl
        rwa [List.take_length] at this
      have hb := ih body (env ++ [v]) h' (says :: fact P env.length x :: (besides env.length F x ++ keep env.length (writes P x) F)) post loop
        (All.cons hs (All.cons (hx.2 v h' hr) ((besides_sound W P f env h h' F x v hF hr).append (hF.keep hsame [v]))))
        (fun k q hk => by have := hp k q hk; simp; omega) (fun b m inv hk => by have := hl b m inv hk; simp; omega)
        (by simpa using hc.2)
      simp only [eval, hr]
      have hb := hb.1
      cases hs : eval W P f (env ++ [v]) h' body with
      | val w k =>
        rw [hs] at hb; intro k q hk
        have := hb k q hk
        rwa [List.take_append_of_le_length (hp k q hk)] at this
      | recur ws k =>
        rw [hs] at hb; obtain ⟨b, m, inv, h1, h2, h3⟩ := hb
        rw [List.take_append_of_le_length (hl b m inv h1)] at h3
        exact ⟨b, m, inv, h1, h2, h3⟩
      | wrong => rw [hs] at hb; exact hb
      | stop => trivial
      | stuck => trivial
      | fuel => trivial
    | recur ws k => simp only [eval, hr]; trivial
    | wrong => have := hx.1; rw [hr] at this; exact this.elim
    | stop => simp only [eval, hr]; trivial
    | stuck => simp only [eval, hr]; trivial
    | fuel => simp only [eval, hr]; trivial
  | loop inits inv dec body =>
    simp only [check, Bool.and_eq_true] at hc
    refine ⟨?_, fun _ _ _ => rfl⟩
    have h0 := entails_sound (env, h) _ _ hc.1 hF
    rw [Cond.inst_eval _ _ _ _ (Nat.le_refl _), under, List.take_length] at h0
    have := il body env h (inits.map (Atom.eval (env, h))) F post inv (by have := hF.keep (Same.refl (writes P body) h) []; rwa [List.append_nil] at this) hp h0 (by simpa using hc.2)
    simp only [eval]
    cases hs : evalLoop W P f env h (inits.map (Atom.eval (env, h))) body with
    | recur ws k => rw [hs] at this; obtain ⟨b, m, i, h1, _⟩ := this; cases h1
    | val w k => rw [hs] at this; exact this
    | wrong => rw [hs] at this; exact this
    | stop => trivial
    | stuck => trivial
    | fuel => trivial
  | recur args =>
    refine ⟨?_, fun v h' hv => absurd hv (dead_sound W P (f + 1) (.recur args) env h v h' rfl)⟩
    cases loop with
    | none => simp [check] at hc
    | some l =>
      obtain ⟨b, m, inv⟩ := l
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
      have h0 := entails_sound (env, h) _ _ hc.2 hF
      rw [Cond.inst_eval _ _ _ _ (hl b m inv rfl)] at h0
      simp only [eval]
      exact ⟨b, m, inv, rfl, by simpa using hc.1, h0⟩
  | call chk g args =>
    cases hg : P[g]? with
    | none => simp [check, hg] at hc
    | some d =>
      simp only [check, hg, Bool.and_eq_true, Bool.or_eq_true] at hc
      by_cases hn : args.length = d.arity
      · cases hpre : d.pre.eval (args.map (Atom.eval (env, h)), h) with
        | false =>
          rcases hc.1 with hk | hk
          · exact other .stop (by simp [eval, hg, hn, hpre, failed, hk]) trivial (by simp)
          · have h0 := entails_sound (env, h) _ _ hk hF
            rw [Cond.inst_eval _ _ _ _ (Nat.zero_le _)] at h0
            simp only [under, List.take_zero, List.nil_append] at h0
            rw [h0] at hpre; cases hpre
        | true =>
          have hd := checked_fun hP (List.mem_of_getElem? hg)
          simp only [checkFun, Bool.and_eq_true] at hd
          have hlen : (args.map (Atom.eval (env, h))).length = d.arity := by simpa using hn
          have := (ih d.body (args.map (Atom.eval (env, h))) h [d.pre] (some (d.arity, d.post)) none
            (All.cons hpre (by intro c hc; cases hc)) (by intro k q hk; injection hk with hk; injection hk with hk; omega) (by simp)
            (by rw [hlen]; exact hd.2)).1
          cases hs : eval W P f (args.map (Atom.eval (env, h))) h d.body with
          | val v k =>
            rw [hs] at this
            have hq := this d.arity d.post rfl
            rw [← hlen, List.take_length] at hq
            refine value v k hc.2 ?_ (by simp [eval, hg, hn, hpre, hs])
            simp only [fact, hg]
            apply guard_eval; intro hb
            simp only [Bool.and_eq_true, List.all_eq_true] at hb
            rw [Cond.inst_eval _ _ _ _ (Nat.zero_le _)]
            have : args.map (Atom.eval (env ++ [v], k)) = args.map (Atom.eval (env, h)) :=
              List.map_congr_left (fun a ha => Atom.fits_eval env [v] h k a (hb.1 a ha))
            simpa [under, this, Atom.eval, look_new] using hq
          | wrong => rw [hs] at this; exact this.elim
          | recur ws k => exact other .stuck (by simp [eval, hg, hn, hpre, hs]) trivial (by simp)
          | stop => exact other .stop (by simp [eval, hg, hn, hpre, hs]) trivial (by simp)
          | stuck => exact other .stuck (by simp [eval, hg, hn, hpre, hs]) trivial (by simp)
          | fuel => exact other .fuel (by simp [eval, hg, hn, hpre, hs]) trivial (by simp)
      · exact other .stuck (by simp [eval, hg, hn]) trivial (by simp)

theorem rounds_step (W : World) (P : Prog) (hP : checkProg P = true) (f : Nat) (ih : Runs W P f) (il : Rounds W P f) : Rounds W P (f + 1) := by
  intro body env h vs F post inv hF hp hv hc
  have hsame := (frames W P hP f).1 body (env ++ vs) h
  have hb := (ih body (env ++ vs) h (inv :: keep env.length (writes P body) F) post (some (env.length, vs.length, inv))
    (All.cons hv (hF.again (Same.refl _ h) vs)) (fun k q hk => by have := hp k q hk; simp; omega)
    (fun b m i hk => by injection hk with hk; injection hk with hk; simp; omega) (by simpa using hc)).1
  simp only [evalLoop]
  cases hs : eval W P f (env ++ vs) h body with
  | val w k =>
    rw [hs] at hb; intro k q hk
    have := hb k q hk
    rwa [List.take_append_of_le_length (hp k q hk)] at this
  | recur ws k =>
    rw [hs] at hb hsame; obtain ⟨b, m, i, h1, h2, h3⟩ := hb
    injection h1 with h1; injection h1 with hb1 h1; injection h1 with hm hi
    subst hb1; subst hm; subst hi
    simp only [h2, ite_true]
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at h3
    exact il body env k ws F post inv (by have := hF.again hsame []; rwa [List.append_nil] at this) hp h3 (by rw [h2]; exact hc)
  | wrong => rw [hs] at hb; exact hb
  | stop => trivial
  | stuck => trivial
  | fuel => trivial

theorem runs (W : World) (P : Prog) (hP : checkProg P = true) (f : Nat) : Runs W P f ∧ Rounds W P f := by
  induction f with
  | zero =>
    constructor
    · intro e env h F post loop _ _ _ _
      simp only [eval]
      exact ⟨trivial, fun v h' hv => by cases hv⟩
    · intro body env h vs F post inv _ _ _ _
      simp only [evalLoop]; trivial
  | succ f ih => exact ⟨runs_step W P hP f ih.1 ih.2, rounds_step W P hP f ih.1 ih.2⟩

/-- The checker said yes to the program P. Then a function d of P, called with any values and any memory for which its `:pre`
holds, and for any number of steps, does not come to a check that was left out and would have failed. -/
theorem checked_never_wrong (W : World) (P : Prog) (hP : checkProg P = true) (d : Fun) (hd : d ∈ P) (vs : List Val) (h : Heap) (steps : Nat)
    (hn : vs.length = d.arity) (hpre : d.pre.eval (vs, h) = true) : eval W P steps vs h d.body ≠ .wrong := by
  have := ((runs W P hP steps).1 d.body vs h [d.pre] (some (d.arity, d.post)) none (All.cons hpre (by intro c hc; cases hc))
    (by intro k q hk; injection hk with hk; injection hk with hk; omega) (by simp)
    (by rw [hn]; have := checked_fun hP hd; simp only [checkFun, Bool.and_eq_true] at this; exact this.2)).1
  intro hw; rw [hw] at this; exact this

/-- And if it returns, its `:post` holds of the arguments, the result and the memory then. -/
theorem checked_post (W : World) (P : Prog) (hP : checkProg P = true) (d : Fun) (hd : d ∈ P) (vs : List Val) (h h' : Heap) (v : Val)
    (steps : Nat) (hn : vs.length = d.arity) (hpre : d.pre.eval (vs, h) = true) (hr : eval W P steps vs h d.body = .val v h') :
    d.post.eval (vs ++ [v], h') = true := by
  have := ((runs W P hP steps).1 d.body vs h [d.pre] (some (d.arity, d.post)) none (All.cons hpre (by intro c hc; cases hc))
    (by intro k q hk; injection hk with hk; injection hk with hk; omega) (by simp)
    (by rw [hn]; have := checked_fun hP hd; simp only [checkFun, Bool.and_eq_true] at this; exact this.2)).1
  rw [hr] at this
  have := this d.arity d.post rfl
  rwa [← hn, List.take_length] at this

end Ki
