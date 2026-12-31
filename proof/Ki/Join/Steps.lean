import Ki.Join.Memory
/-! What is known while the two run side by side, and the steps with nothing inside. -/
namespace Ki.Join
open Ki.Own (T V Step E St Cell Leaf)
open Ki.Code (W Mem Stack ld st)

/-! ### What the code comes to, given steps enough -/

def Goes (k : Stack) (Q : List Code.Fun) (env : List W) (m : Mem) (c : Code.Exp) (r : Code.Res) : Prop := ∃ f0, ∀ f, f0 ≤ f → Code.eval k Q f env m c = r

/-- The program stops, or a check that was left out would have failed. -/
def Bad (r : Code.Res) : Prop := r = .stop ∨ r = .wrong

theorem bad_failed (c : Chk) : Bad (Code.failed c) := by unfold Code.failed; split <;> simp [Bad]

theorem Goes.bind {k : Stack} {Q : List Code.Fun} {env ws : List W} {m m' : Mem} {x r : Code.Exp} {q : Code.Res} (h : Goes k Q env m x (.val ws m')) (g : Goes k Q (env ++ ws) m' r q) :
    Goes k Q env m (.bind x r) q := by
  obtain ⟨a, h⟩ := h; obtain ⟨b, g⟩ := g
  refine ⟨max a b + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Code.eval, h f (by omega)]; exact g f (by omega)

theorem Goes.bad {k : Stack} {Q : List Code.Fun} {env : List W} {m : Mem} {x r : Code.Exp} {q : Code.Res} (h : Goes k Q env m x q) (b : Bad q) : Goes k Q env m (.bind x r) q := by
  obtain ⟨a, h⟩ := h
  refine ⟨a + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Code.eval, h f (by omega)]; rcases b with rfl | rfl <;> rfl

theorem Goes.one {k : Stack} {Q : List Code.Fun} {env : List W} {m : Mem} {x : Code.Exp} {q : Code.Res} (h : ∀ f, Code.eval k Q (f + 1) env m x = q) : Goes k Q env m x q :=
  ⟨1, fun f hf => by obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩; exact h f⟩

/-! ### What is known -/

def Below (n : Nat) : Code.Atom → Prop | .var i => i < n | .lit _ => True
def Adr.at (env : List W) (x : Adr) : W := x.1.eval env + BitVec.ofNat 64 x.2

theorem eval_more {env ws : List W} {a : Code.Atom} (h : Below env.length a) : a.eval (env ++ ws) = a.eval env := by
  cases a with
  | lit w => rfl
  | var i => simp only [Below] at h; simp [Code.Atom.eval, Code.look, List.getElem?_append_left h]
theorem at_more {env ws : List W} {x : Adr} (h : Below env.length x.1) : Adr.at (env ++ ws) x = Adr.at env x := by simp only [Adr.at, eval_more h]
theorem Below.more {n k : Nat} {a : Code.Atom} (h : Below n a) : Below (n + k) a := by cases a <;> simp only [Below] at * ; omega
theorem at_zero {env : List W} {a : Code.Atom} : Adr.at env (a, 0) = a.eval env := by simp [Adr.at]
theorem at_new {env ws : List W} {i : Nat} {w : W} (h : ws[i]? = some w) : Adr.at (env ++ ws) (.var (env.length + i), 0) = w := by
  rw [at_zero]; simp [Code.Atom.eval, Code.look, List.getElem?_append_right, h]

variable {Λ : Lays} {L L' : Map}

/-- The value v is what is said of a variable. -/
def Stands (Λ : Lays) (L : Map) (env : List W) (δ : Ds) (v : V) : Prop := match δ.2 with
  | some x => Enc Λ L δ.1 v (Adr.at env x) ∧ Below env.length x.1
  | none => δ.1 = .unit → v = .unit

/-- A word that is a pointer read from memory, or the address of an element: so long as the cell is there, that is so. -/
structure Known (Λ : Lays) (L : Map) (mem : List Cell) (Γ : List Ds) (ρ : List V) (K : Kn) (env : List W) (m : Mem) : Prop where
  vars : ∀ (i : Nat) (δ : Ds), Γ[i]? = some δ → ∃ v, ρ[i]? = some v ∧ Stands Λ L env δ v
  sums : ∀ i x, (i, x) ∈ K.sums → i < env.length ∧ Below env.length x.1 ∧ Code.look env i = Adr.at env x
  ptrs : ∀ x i u, (x, i, u) ∈ K.ptrs → i < env.length ∧ Below env.length x.1 ∧ ∃ c l p w t o, L c = some l ∧ (cont mem c).isSome ∧ l.leads Λ p (.ptr w t) o ∧
    Adr.at env x = BitVec.ofNat 64 (l.base + o) ∧ Code.look env i = ld m (BitVec.ofNat 64 (l.base + o)) 8
  elems : ∀ a x z i, ((a, x, z), i) ∈ K.elems → i < env.length ∧ Below env.length a.1 ∧ Below env.length x.1 ∧ ∃ c l t, L c = some l ∧ (cont mem c).isSome ∧ l.sh = .arr t ∧
    Adr.at env a = BitVec.ofNat 64 l.base ∧ (Adr.at env x).toNat < l.cnt ∧ Code.look env i = BitVec.ofNat 64 (l.base + 8 + (Adr.at env x).toNat * z)

variable {mem mem' : List Cell} {Z : Site} {d : Nat}
variable {Γ : List Ds} {ρ : List V} {K : Kn} {env : List W} {m m' : Mem}

theorem Stands.grow {δ : Ds} {v : V} (g : Grow L L') (h : Stands Λ L env δ v) : Stands Λ L' env δ v := by
  obtain ⟨t, x⟩ := δ
  cases x with
  | none => exact h
  | some x => exact ⟨h.1.grow g, h.2⟩
theorem Stands.weak {δ : Ds} {v : V} (u : Bool) (h : Stands Λ L env δ v) : Stands Λ L env (δ.1.weak u, δ.2) v := by
  obtain ⟨t, x⟩ := δ
  cases x with
  | none => intro e; refine h ?_; cases t <;> simp_all [Sh.weak]
  | some x => exact ⟨h.1.weak u, h.2⟩

theorem Stands.more {δ : Ds} {v : V} (h : Stands Λ L env δ v) (ws : List W) : Stands Λ L (env ++ ws) δ v := by
  obtain ⟨t, x⟩ := δ
  cases x with
  | none => exact h
  | some x => exact ⟨by simp only [at_more h.2]; exact h.1, by rw [List.length_append]; exact h.2.more⟩

theorem look_more' {i : Nat} (h : i < env.length) (ws : List W) : Code.look (env ++ ws) i = Code.look env i := eval_more (a := .var i) h

theorem Known.more (N : Known Λ L mem Γ ρ K env m) (ws : List W) : Known Λ L mem Γ ρ K (env ++ ws) m where
  vars i δ h := let ⟨v, a, b⟩ := N.vars i δ h; ⟨v, a, b.more ws⟩
  sums i x h := by
    obtain ⟨a, b, c⟩ := N.sums i x h
    exact ⟨by rw [List.length_append]; omega, by rw [List.length_append]; exact b.more, by rw [look_more' a, at_more b, c]⟩
  ptrs x i u h := by
    obtain ⟨a, b, c, l, p, w, t, o, h1, h0, h2, h3, h4⟩ := N.ptrs x i u h
    exact ⟨by rw [List.length_append]; omega, by rw [List.length_append]; exact b.more, c, l, p, w, t, o, h1, h0, h2, by rw [at_more b, h3], by rw [look_more' a, h4]⟩
  elems a x z i h := by
    obtain ⟨b1, b2, b3, c, l, t, h1, h2, h3, h4, h5, h6⟩ := N.elems a x z i h
    exact ⟨by rw [List.length_append]; omega, by rw [List.length_append]; exact b2.more, by rw [List.length_append]; exact b3.more, c, l, t, h1, h2, h3, by rw [at_more b2, h4], by rw [at_more b3]; exact h5,
      by rw [look_more' b1, at_more b3, h6]⟩

theorem Known.moves (N : Known Λ L mem Γ ρ K env m) (g : Grow L L') (M : Moves Λ Z L mem mem' m m') : Known Λ L' mem' Γ ρ K env m' where
  vars i δ h := let ⟨v, a, b⟩ := N.vars i δ h; ⟨v, a, b.grow g⟩
  sums := N.sums
  ptrs x i u h := by
    obtain ⟨a, b, c, l, p, w, t, o, h1, h0, h2, h3, h4⟩ := N.ptrs x i u h
    exact ⟨a, b, c, l, p, w, t, o, g _ _ h1, M.live h0, h2, h3, by rw [h4, M.ptr c l p w t o h1 h0 h2]⟩
  elems a x z i h := by
    obtain ⟨b1, b2, b3, c, l, t, h1, h2, r⟩ := N.elems a x z i h
    exact ⟨b1, b2, b3, c, l, t, g _ _ h1, M.live h2, r⟩

theorem Known.push (N : Known Λ L mem Γ ρ K env m) {δ : Ds} {v : V} (h : Stands Λ L env δ v) : Known Λ L mem (δ :: Γ) (v :: ρ) K env m :=
  ⟨fun i δ' e => by
    cases i with
    | zero => simp at e; subst e; exact ⟨v, rfl, h⟩
    | succ i => simp at e; simpa using N.vars i δ' e, N.sums, N.ptrs, N.elems⟩

theorem lookup_mem {α β} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (x, y) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e; simp at h; subst h; have := eq_of_beq e; subst this; simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem Known.res (N : Known Λ L mem Γ ρ K env m) (a : Code.Atom) : Adr.at env (K.res a) = a.eval env := by
  cases a with
  | lit w => exact at_zero
  | var i =>
    simp only [Kn.res]
    cases h : K.sums.lookup i with
    | none => exact at_zero
    | some x => exact (N.sums i x (lookup_mem h)).2.2.symm

theorem Known.below (N : Known Λ L mem Γ ρ K env m) {a : Code.Atom} (h : Below env.length (K.res a).1) : Below env.length a := by
  cases a with
  | lit w => trivial
  | var i =>
    simp only [Kn.res] at h
    cases e : K.sums.lookup i with
    | none => simpa [e] using h
    | some x => exact (N.sums i x (lookup_mem e)).1

theorem Known.var (N : Known Λ L mem Γ ρ K env m) {i : Nat} {t : Sh} {x : Adr} (h : var Γ i = some (t, x)) :
    ∃ v, ρ[i]? = some v ∧ Enc Λ L t v (Adr.at env x) ∧ Below env.length x.1 ∧ t.word = true := by
  simp only [Join.var] at h
  split at h
  · split at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v, a, b⟩ := N.vars _ _ (by assumption)
    exact ⟨v, a, b.1, b.2, by assumption⟩
  · simp at h

theorem Known.is (N : Known Λ L mem Γ ρ K env m) {i : Nat} {t : Sh} {a : Code.Atom} (h : isAt K Γ i t a = true) : ∃ v, ρ[i]? = some v ∧ Enc Λ L t v (a.eval env) ∧ t.word = true := by
  simp only [isAt, decide_eq_true_eq] at h
  obtain ⟨v, h1, h2, _, h3⟩ := N.var h
  rw [N.res] at h2; exact ⟨v, h1, h2, h3⟩

/-! ### Running ahead -/

theorem Known.base (N : Known Λ L mem Γ ρ K env m) {a : Code.Atom} (h : a ∈ bases Γ K) : Below env.length a := by
  simp only [bases, List.mem_append, List.mem_filterMap, List.mem_map] at h
  rcases h with (⟨δ, h1, h2⟩ | ⟨⟨y, i, u⟩, h1, h2⟩) | ⟨⟨⟨a', x, z⟩, i⟩, h1, h2⟩
  · obtain ⟨i, h1⟩ := List.mem_iff_getElem?.1 h1
    split at h2 <;> simp at h2
    subst h2
    obtain ⟨v, _, _, h4⟩ := N.vars _ _ h1
    exact h4
  · subst h2; exact (N.ptrs _ _ _ h1).1
  · subst h2; exact (N.elems _ _ _ _ h1).1

/-- The code c with the words env goes on as c' with ws more. -/
def Runs (k : Stack) (Q : List Code.Fun) (env : List W) (m : Mem) (c : Code.Exp) (ws : List W) (m' : Mem) (c' : Code.Exp) : Prop := ∀ q, Goes k Q (env ++ ws) m' c' q → Goes k Q env m c q

theorem Runs.refl {k : Stack} {Q : List Code.Fun} {c : Code.Exp} : Runs k Q env m c [] m c := fun q h => by simpa using h
theorem Runs.trans {k : Stack} {Q : List Code.Fun} {c c1 c2 : Code.Exp} {ws ws' : List W} {m2 : Mem} (a : Runs k Q env m c ws m' c1) (b : Runs k Q (env ++ ws) m' c1 ws' m2 c2) :
    Runs k Q env m c (ws ++ ws') m2 c2 := fun q h => a q (b q (by simpa using h))
theorem Runs.one {k : Stack} {Q : List Code.Fun} {x r : Code.Exp} {ws : List W} (h : ∀ f, Code.eval k Q (f + 1) env m x = .val ws m') : Runs k Q env m (.bind x r) ws m' r :=
  fun _ g => (Goes.one h).bind g

theorem u64_canon (w : W) : u64.canon w = w := Code.canon64 _ _

/-- Words are added, and multiplied, as numbers of 64 bits are. -/
theorem add_word (a b : W) : u64.word (u64.wrap (u64.val a + u64.val b)) = a + b := by
  have e1 : ∀ w : W, u64.val w = w.toNat := Code.val_u64
  rw [e1, e1, ← u64_canon (a + b)]
  show BitVec.ofInt 64 _ = BitVec.ofInt 64 (u64.wrap _)
  congr 1; apply Code.wrap_congr
  simp only [BitVec.toNat_add, u64, IntTy.bits]; omega
theorem mul_word (a b : W) : u64.word (u64.wrap (u64.val a * u64.val b)) = a * b := by
  have e1 : ∀ w : W, u64.val w = w.toNat := Code.val_u64
  rw [e1, e1, ← u64_canon (a * b)]
  show BitVec.ofInt 64 _ = BitVec.ofInt 64 (u64.wrap _)
  congr 1; apply Code.wrap_congr
  simp only [BitVec.toNat_mul, u64, IntTy.bits]; simp

theorem ofNat_mul (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, ← Nat.mul_mod]

/-- One more word is known to be an address. -/
theorem Known.sum (N : Known Λ L mem Γ ρ K env m) {x : Adr} {w : W} (b : Below env.length x.1) (h : Adr.at env x = w) : Known Λ L mem Γ ρ { K with sums := (env.length, x) :: K.sums } (env ++ [w]) m := by
  refine ⟨(N.more _).vars, fun i y hy => ?_, (N.more _).ptrs, (N.more _).elems⟩
  simp only [List.mem_cons] at hy
  rcases hy with e | hy
  · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    refine ⟨by simp, by rw [List.length_append]; exact b.more, ?_⟩
    rw [at_more b, h]; simp [Code.look]
  · exact (N.more _).sums i y hy

theorem Known.adds (N : Known Λ L mem Γ ρ K env m) (a : Code.Atom) (o : W) : Adr.at env ((K.res a).1, (K.res a).2 + o.toNat) = a.eval env + o := by
  rw [← N.res a]; simp only [Adr.at, BitVec.add_assoc]; rw [← ofNat_add]; simp

theorem eat_ok {k : Stack} {Q : List Code.Fun} : ∀ (c : Code.Exp) (K : Kn) (env : List W), Known Λ L mem Γ ρ K env m →
    ∀ K' n' c', eat Γ K env.length c = (K', n', c') → ∃ ws, n' = (env ++ ws).length ∧ Known Λ L mem Γ ρ K' (env ++ ws) m ∧ Runs k Q env m c ws m c' := by
  intro c
  have stay : ∀ (c : Code.Exp) (K : Kn) (env : List W), Known Λ L mem Γ ρ K env m → ∀ K' n' c', (K, env.length, c) = (K', n', c') →
      ∃ ws, n' = (env ++ ws).length ∧ Known Λ L mem Γ ρ K' (env ++ ws) m ∧ Runs k Q env m c ws m c' := by
    intro c K env N K' n' c' e
    simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨[], by simp, by simpa using N, Runs.refl⟩
  induction c with
  | bind x r ihx ih =>
    clear ihx
    intro K0 env N K' n' c' h
    unfold eat at h
    split at h
    · -- an address with a number added
      rename_i t ck a o r' heq
      simp only [Code.Exp.bind.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      simp only at h
      split at h
      · rename_i hc; obtain ⟨rfl, hb, hq⟩ := hc
        have bl := N.base (List.contains_iff_mem.1 hb)
        have N1 := N.sum (by exact bl) (N.adds a o)
        obtain ⟨ws, h1, h2, h3⟩ := ih _ (env ++ [a.eval env + o]) N1 K' n' c' (by simpa using h)
        refine ⟨[a.eval env + o] ++ ws, by simpa using h1, by simpa using h2, Runs.trans (Runs.one fun f => ?_) h3⟩
        simp only [Code.eval, Op.fails, Op.run, Bool.false_eq_true, ite_false, Code.Res.val.injEq, and_true, List.cons.injEq]
        exact add_word _ _
      · exact stay _ _ _ N _ _ _ h
    · exact stay _ _ _ N _ _ _ h
  | _ => intro K env N K' n' c' h; exact stay _ _ _ N _ _ _ (by simpa only [eat] using h)

/-! ### One step -/

/-- What the program came to (r), against what the code c does: it goes on as c' with n' words, or stops too. mem: the cells before.
Of a program that takes what is there no more (`gone`), or one thing for another (`stuck`), nothing is said: that this does not happen the types show (`Ki.Own.Sound`). -/
def SeqOk (Λ : Lays) (L : Map) (Z : Site) (Q : List Code.Fun) (d : Nat) (mem : List Cell) (Γ : List Ds) (ρ : List V) (env : List W) (m : Mem) (c : Code.Exp) (δ : Ds) (K' : Kn) (n' : Nat) (c' : Code.Exp) (r : Own.Res × St) : Prop :=
  match r.1 with
  | .ok v => ∃ L' ws m', Grow L L' ∧ n' = (env ++ ws).length ∧ Known Λ L' r.2.mem (δ :: Γ) (v :: ρ) K' (env ++ ws) m' ∧ Rep Λ Z L' d r.2.mem m' ∧ Moves Λ Z L mem r.2.mem m m' ∧ Runs Z.k Q env m c ws m' c'
  | .stop => ∃ q, Bad q ∧ Goes Z.k Q env m c q
  | .err .. | .again _ => False
  | _ => True

variable {Q : List Code.Fun}

theorem SeqOk.word {s : St} {x c' : Code.Exp} {t : Sh} {v : V} {w : W} (N : Known Λ L s.mem Γ ρ K env m) (R : Rep Λ Z L d s.mem m) (e : Enc Λ L t v w)
    (h : ∀ f, Code.eval Z.k Q (f + 1) env m x = .val [w] m) : SeqOk Λ L Z Q d s.mem Γ ρ env m (.bind x c') (t, some (.var env.length, 0)) K (env.length + 1) c' (.ok v, s) :=
  ⟨L, [w], m, .refl, by simp, (N.more _).push ⟨by have := at_new (env := env) (ws := [w]) (i := 0) (w := w) rfl; rw [Nat.add_zero] at this; rw [this]; exact e, by simp [Below]⟩, R, .refl, Runs.one h⟩

theorem SeqOk.still {s : St} {c : Code.Exp} {δ : Ds} {v : V} (N : Known Λ L s.mem Γ ρ K env m) (R : Rep Λ Z L d s.mem m) (e : Stands Λ L env δ v) :
    SeqOk Λ L Z Q d s.mem Γ ρ env m c δ K env.length c (.ok v, s) := ⟨L, [], m, .refl, by simp, by simpa using N.push e, R, .refl, Runs.refl⟩

theorem SeqOk.stops {s : St} {x c' r : Code.Exp} {δ : Ds} {n' : Nat} {K' : Kn} {q : Code.Res} (b : Bad q) (h : ∀ f, Code.eval Z.k Q (f + 1) env m x = q) :
    SeqOk Λ L Z Q d mem Γ ρ env m (.bind x r) δ K' n' c' (.stop, s) := ⟨q, b, (Goes.one h).bad b⟩

/-- A pointer is read from memory, or was read before. -/
theorem follow_ok {s : St} (F : Fits Λ) (N : Known Λ L s.mem Γ ρ K env m) (R : Rep Λ Z L d s.mem m) {c c' : Code.Exp} {a : Adr} {v w : Bool} {t : Sh} {δ : Ds} {K' : Kn} {n' : Nat}
    (h : follow K env.length c a v w t = some (δ, K', n', c')) (bl : Below env.length a.1) {c1 : Nat} {l : Loc} {p : List Step} {o : Nat} {x : V} (hl : L c1 = some l) (hv : (cont s.mem c1).isSome)
    (hp : l.leads Λ p (.ptr w t) o) (ha : Adr.at env a = BitVec.ofNat 64 (l.base + o)) (hx : Enc Λ L (.ptr w t) x (ld m (BitVec.ofNat 64 (l.base + o)) 8)) :
    SeqOk Λ L Z Q d s.mem Γ ρ env m c δ K' n' c' (.ok x, s) := by
  have hx : Enc Λ L (.ptr (w && v) t) x (ld m (BitVec.ofNat 64 (l.base + o)) 8) := hx.weak v
  have known : ∀ {j u}, K.ptr a = some (j, u) → Enc Λ L (.ptr (w && v) t) x (Code.look env j) ∧ j < env.length := by
    intro j u e
    obtain ⟨b1, _, _, _, _, _, _, _, _, _, _, g3, g4⟩ := N.ptrs _ _ _ (lookup_mem e)
    rw [g4, ← g3, ha]; exact ⟨hx, b1⟩
  have old : (match K.ptr a with
      | some (j, u) => if u = .ptr w t then some (((.ptr (w && v) t, some (.var j, 0)), K, env.length, c) : Ds × Kn × Nat × Code.Exp) else none
      | none => none) = some (δ, K', n', c') → SeqOk Λ L Z Q d s.mem Γ ρ env m c δ K' n' c' (.ok x, s) := by
    intro h
    split at h <;> try simp at h
    rename_i j u e
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨k1, k2⟩ := known e
    exact .still N R ⟨by rw [at_zero]; exact k1, k2⟩
  simp only [follow] at h
  split at h
  · rename_i u b r
    split at h
    · rename_i hc; obtain ⟨rfl, hr⟩ := hc
      have hb : b.eval env = BitVec.ofNat 64 (l.base + o) := by rw [← N.res b, hr, ha]
      have fr := R.free F (n := 8) hl hp (by simp [Sh.size])
      have run : ∀ f, Code.eval Z.k Q (f + 1) env m (.load u64 b) = .val [ld m (BitVec.ofNat 64 (l.base + o)) 8] m := by
        intro f
        simp only [Code.eval, hb]
        split
        · rename_i e; rw [hb] at e
          rcases e with e | e
          · exact (fr e).elim
          · simp [u64] at e
        · rw [u64_canon]; rfl
      split at h
      · -- the same word again
        rename_i j u e
        split at h <;> simp at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨k1, k2⟩ := known e
        obtain ⟨b1, _, _, _, _, _, _, _, _, _, _, g3, g4⟩ := N.ptrs _ _ _ (lookup_mem e)
        refine ⟨L, [ld m (BitVec.ofNat 64 (l.base + o)) 8], m, .refl, by simp, (N.sum (x := (.var j, 0)) b1 (by rw [at_zero]; show Code.look env j = _; rw [g4, ← g3, ha])).push ⟨?_, by simp only [Below, List.length_append]; omega⟩, R, .refl, Runs.one run⟩
        rw [at_zero]; show Enc _ _ _ _ (Code.look _ j); rw [look_more' k2]; exact k1
      · simp at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have N' : Known Λ L s.mem Γ ρ { K with ptrs := (a, env.length, .ptr w t) :: K.ptrs } (env ++ [ld m (BitVec.ofNat 64 (l.base + o)) 8]) m := by
          refine ⟨(N.more _).vars, (N.more _).sums, fun y i u hy => ?_, (N.more _).elems⟩
          simp only [List.mem_cons] at hy
          rcases hy with e | hy
          · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
            exact ⟨by simp, by rw [List.length_append]; exact bl.more, c1, l, p, w, t, o, hl, hv, hp, by rw [at_more bl, ha], by simp [Code.look]⟩
          · exact (N.more _).ptrs y i u hy
        exact ⟨L, [_], m, .refl, by simp, N'.push ⟨by rw [at_zero]; simpa [Code.Atom.eval, Code.look] using hx, by simp [Below]⟩, R, .refl, Runs.one run⟩
    · exact old h
  · exact old h

theorem bit_val {b : Bool} : tru.val (if b then 1 else 0) = (b.toNat : Int) := by cases b <;> decide

theorem at_cont {s : St} {c : Nat} {p : List Step} : s.at c p = (cont s.mem c).bind (·.at p) := by
  simp only [St.at, cont]

theorem leaf_ok {P : Own.Prog} {World : Own.World} {θ : List Nat} {N' : Nat} {s : St} (F : Fits Λ) (H : Z.Ok) (N : Known Λ L s.mem Γ ρ K env m) (R : Rep Λ Z L d s.mem m) {c : Code.Exp} {l : Leaf}
    {δ : Ds} {n' : Nat} {c' : Code.Exp} {K' : Kn} (h : leaf Λ Z.S Γ K env.length c l = some (δ, K', n', c')) : SeqOk Λ L Z Q d s.mem Γ ρ env m c δ K' n' c' (Own.leaf P World θ N' ρ s l) := by
  have R0 := R
  cases l <;> simp only [leaf] at h <;> try (simp at h; done)
  case var i =>
    cases e : Γ[i]? with
    | none => simp [e] at h
    | some δ' =>
      simp [e] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨v, h1, h2⟩ := N.vars i _ e
      simp only [Own.leaf, h1]; exact .still N R h2
  case weak u r i =>
    cases e : Γ[i]? with
    | none => simp [e] at h
    | some δ' =>
      simp [e] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨v, h1, h2⟩ := N.vars i _ e
      simp only [Own.leaf, h1]; exact .still N R (h2.weak u)
  case str bs =>
    obtain ⟨w, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> simp at h
    rename_i hS
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨L', g, h1, h2, h3⟩ := Rep.str (t := .arr (.num 8 false)) H R hS
    simp only [Own.leaf]
    refine ⟨L', [], m, g, by simp, ?_, h2, h3, Runs.refl⟩
    rw [List.append_nil]
    exact (N.moves g h3).push ⟨⟨_, [], _, 0, rfl, h1, ⟨rfl, trivial⟩, by rw [at_zero]; simp [Code.Atom.eval], by simp⟩, trivial⟩
  case lit w g n =>
    split at h <;> simp at h
    rename_i hw; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Bool.and_eq_true] at hw
    exact .still N R ⟨⟨n, rfl, hw.2, at_zero⟩, trivial⟩
  case bit b =>
    simp at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact .still N R ⟨⟨b, rfl, at_zero⟩, trivial⟩
  case unit =>
    simp at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact .still N R (fun _ => rfl)
  case ar o w g i j =>
    split at h <;> try simp at h
    rename_i ck _ _ _
    obtain ⟨⟨hw, rfl, rfl, ha, hb⟩, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨_, h1, ⟨x, rfl, hx, ex⟩, _⟩ := N.is ha
    obtain ⟨_, h2, ⟨y, rfl, hy, ey⟩, _⟩ := N.is hb
    simp only [Own.leaf, h1, h2, arith_eq o hw hx]
    by_cases hf : (opOf o).fails (ity w g) x y = true
    · simp only [hf, ite_true]
      refine .stops (bad_failed ck) (fun f => ?_)
      simp only [Code.eval, ex, ey, val_in hw hx, val_in hw hy, hf, ite_true]
    · have e := arith_eq o hw (y := y) hx
      simp only [hf, Bool.false_eq_true, ite_false] at e ⊢
      refine .word N R ⟨_, rfl, arith_in e, rfl⟩ (fun f => ?_)
      simp only [Code.eval, ex, ey, val_in hw hx, val_in hw hy, hf, Bool.false_eq_true, ite_false]; rfl
  case cmp o w g i j =>
    split at h <;> try simp at h
    obtain ⟨⟨hw, rfl, rfl, ha, hb⟩, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨_, h1, ⟨x, rfl, hx, ex⟩, _⟩ := N.is ha
    obtain ⟨_, h2, ⟨y, rfl, hy, ey⟩, _⟩ := N.is hb
    simp only [Own.leaf, h1, h2]
    refine .word N R ⟨_, rfl, rfl⟩ (fun f => ?_)
    simp only [Code.eval, ex, ey, val_in hw hx, val_in hw hy, cmp_eq]
  case eqb o i j =>
    split at h <;> try simp at h
    · obtain ⟨⟨rfl, rfl, ha, hb⟩, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨_, h1, ⟨x, rfl, ex⟩, _⟩ := N.is ha
      obtain ⟨_, h2, ⟨y, rfl, ey⟩, _⟩ := N.is hb
      simp only [Own.leaf, h1, h2]
      refine .word N R ⟨_, rfl, rfl⟩ (fun f => ?_)
      simp only [Code.eval, ex, ey, bit_val, cmp_eq]
    · obtain ⟨⟨⟨rfl, rfl, hb⟩, rfl, ha⟩, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨_, h1, ⟨x, rfl, ex⟩, _⟩ := N.is ha
      obtain ⟨_, h2, ⟨y, rfl, ey⟩, _⟩ := N.is hb
      have hy : y = false := by cases y with | false => rfl | true => simp [Code.Atom.eval] at ey
      subst hy
      simp only [Own.leaf, h1, h2]
      refine .word N R (w := if x then 0 else 1) ⟨_, rfl, ?_⟩ (fun f => ?_)
      · cases x <;> rfl
      · simp only [Code.eval, ex, Op.fails, Bool.false_eq_true, ite_false]
        exact congrArg (fun w => Code.Res.val [w] m) (by simp only [Code.Atom.eval]; cases x <;> decide)
  case cast chk w g w' g' i =>
    split at h <;> try simp at h
    · rename_i ck _ _
      obtain ⟨⟨hc, hw, hw', rfl, rfl, ha⟩, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨_, h1, ⟨x, rfl, hx, ex⟩, _⟩ := N.is ha
      subst hc
      simp only [Own.leaf, h1, ite_true]
      by_cases hf : Own.inRange w' g' x = true
      · simp only [hf, ite_true]
        refine .word N R ⟨_, rfl, hf, rfl⟩ (fun f => ?_)
        simp only [Code.eval, ex, val_in hw hx, has_eq hw', hf, ite_true]; rfl
      · simp only [hf, Bool.false_eq_true, ite_false]
        refine .stops (bad_failed ck) (fun f => ?_)
        simp only [Code.eval, ex, val_in hw hx, has_eq hw', hf, Bool.false_eq_true, ite_false]
    · obtain ⟨⟨hc, hw, hw', rfl, rfl, ha⟩, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨_, h1, ⟨x, rfl, hx, ex⟩, _⟩ := N.is ha
      subst hc
      simp only [Own.leaf, h1, Bool.false_eq_true, ite_false]
      let _ : Own.Fz := .none
      refine .word N R ⟨_, rfl, Own.wrap_in _ _ _, rfl⟩ (fun f => ?_)
      simp only [Code.eval, ex, val_in hw hx, wrap_eq hw']; rfl
  case b2n w g i =>
    have key : ∀ (x : Bool), wide w = true → Own.wrap w g x.toNat = x.toNat ∧ Own.inRange w g (x.toNat : Int) = true := by
      intro x hw
      have : Own.inRange w g (x.toNat : Int) = true := by
        rcases wide_cases hw with rfl | rfl | rfl | rfl <;> cases x <;> cases g <;> decide
      exact ⟨in_wrap hw this, this⟩
    split at h <;> try simp at h
    · obtain ⟨⟨hw, rfl, rfl, ha⟩, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨_, h1, ⟨x, rfl, ex⟩, _⟩ := N.is ha
      obtain ⟨k1, k2⟩ := key x hw
      simp only [Own.leaf, h1, k1]
      refine .word N R ⟨_, rfl, k2, rfl⟩ (fun f => ?_)
      simp only [Code.eval, ex, bit_val, has_eq hw, k2, ite_true]; rfl
    · obtain ⟨⟨hw, rfl, rfl, ha⟩, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨_, h1, ⟨x, rfl, ex⟩, _⟩ := N.is ha
      obtain ⟨k1, k2⟩ := key x hw
      simp only [Own.leaf, h1, k1]
      refine .word N R ⟨_, rfl, k2, rfl⟩ (fun f => ?_)
      simp only [Code.eval, ex, bit_val, wrap_eq hw, k1]; rfl
  case load i =>
    split at h
    · rename_i vv w t a hv
      obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4, _⟩, h5, _⟩ := N.var hv
      simp only [Own.leaf, h1, at_cont]
      cases r1 : cont s.mem c1 with
      | none => trivial
      | some vv =>
        obtain ⟨x, r3, r4⟩ := R.says c1 l1 _ h2 r1 _ _ _ h3
        have := (r4.1 u64 rfl).1
        rw [u64_canon] at this
        simp only [Option.bind_some, r3]
        exact follow_ok F N R h h5 h2 (by rw [r1]; rfl) h3 h4 this
    · rename_i vv t a hne hv
      split at h <;> try simp at h
      obtain ⟨⟨hf, hu, hr⟩, rfl, rfl, rfl, rfl⟩ := h
      rename_i u b r
      obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4, _⟩, _⟩ := N.var hv
      simp only [Own.leaf, h1, at_cont]
      cases r1 : cont s.mem c1 with
      | none => trivial
      | some vv =>
        obtain ⟨x, r3, r4⟩ := R.says c1 l1 _ h2 r1 _ _ _ h3
        have hb : b.eval env = BitVec.ofNat 64 (l1.base + o1) := by rw [← N.res b, hr, h4]
        obtain ⟨r5, r6⟩ := r4.1 u hu
        have fr := R.free F (n := u.bytes) h2 h3 (by rw [ty_size hu]; exact Nat.le_refl _)
        simp only [Option.bind_some, r3]
        refine .word N R r5 (fun f => ?_)
        simp only [Code.eval, hb]
        split
        · rename_i e; rw [hb] at e
          rcases e with e | ⟨e1, e2⟩
          · exact (fr e).elim
          · have := r6 e1; omega
        · rfl
    · simp at h
  case through i =>
    split at h <;> try simp at h
    rename_i vv w t a hv
    obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4, _⟩, h5, _⟩ := N.var hv
    simp only [Own.leaf, h1, at_cont]
    cases r1 : cont s.mem c1 with
    | none => trivial
    | some vv =>
      obtain ⟨x, r3, r4⟩ := R.says c1 l1 _ h2 r1 _ _ _ h3
      have := (r4.1 u64 rfl).1
      rw [u64_canon] at this
      simp only [Option.bind_some, r3]
      have fo := follow_ok (Q := Q) F N R h h5 h2 (by rw [r1]; rfl) h3 h4 this
      obtain ⟨c3, p3, l3, o3, rfl, q1⟩ := this
      exact fo
  case store i j =>
    split at h <;> try simp at h
    rename_i t a u b v r hv
    obtain ⟨⟨hf, hu, hr, ha⟩, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4, ro⟩, _⟩ := N.var hv
    obtain ⟨x, h5, h6, _⟩ := N.is ha
    have hb : b.eval env = BitVec.ofNat 64 (l1.base + o1) := by rw [← N.res b, hr, h4]
    simp only [Own.leaf, h1, h5]
    cases r1 : cont s.mem c1 with
    | none =>
      have : s.put c1 p1 x = none := by
        unfold cont at r1; unfold St.put
        cases g : s.mem[c1]? with
        | none => rfl
        | some k => rw [g] at r1; simp only [Option.bind_some] at r1 ⊢; rw [r1]; rfl
      rw [this]; trivial
    | some vv =>
      obtain ⟨s', e1, e2, e3⟩ := Rep.put F H R h2 (ro rfl) r1 h3 hf hu h6
      have fr := R.free F (n := u.bytes) h2 h3 (by rw [ty_size hu]; exact Nat.le_refl _)
      simp only [e1]
      refine ⟨L, [], _, .refl, by simp, ?_, e2, e3, Runs.one fun f => ?_⟩
      · simpa using (N.moves .refl e3).push (δ := (.unit, none)) (v := .unit) (fun _ => rfl)
      · simp only [Code.eval, hb]
        split
        · rename_i e; rw [hb] at e; exact (fr e).elim
        · rfl
  case field i f =>
    split at h <;> try simp at h
    rename_i ww kk a o hv
    split at h <;> try simp at h
    rename_i t q hp
    obtain ⟨ht, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4, ro⟩, h5, _⟩ := N.var hv
    simp only [Own.leaf, h1]
    refine .still N R ⟨⟨c1, _, l1, o1 + q, rfl, h2, ⟨way_append (r := q) h3.1 ?_, ?_⟩, ?_, ro⟩, h5⟩
    · obtain ⟨ll, hl, hq⟩ := Option.bind_eq_some_iff.1 hp
      simp [way, hl, hq, ht, way_nil]
    · cases p1 with
      | nil => trivial
      | cons s p1 => cases s <;> exact h3.2
    · have : Adr.at env (a, o + q) = Adr.at env (a, o) + BitVec.ofNat 64 q := by simp only [Adr.at, BitVec.add_assoc, ofNat_add]
      rw [this, h4, ofNat_add, Nat.add_assoc]
  case len i =>
    split at h <;> try simp at h
    rename_i ww t a u b r hv
    obtain ⟨⟨rfl, hr⟩, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4, _⟩, _⟩ := N.var hv
    obtain ⟨rfl, rfl, _⟩ := Loc.leads.arr F h3
    simp only [Own.leaf, h1, V.span, at_cont]
    cases r1 : cont s.mem c1 with
    | none => trivial
    | some vv =>
      obtain ⟨x, r3, r4⟩ := R.says c1 l1 _ h2 r1 _ _ _ h3
      obtain ⟨vs, rfl, r5, r6⟩ := r4.2 rfl
      have hb : b.eval env = BitVec.ofNat 64 (l1.base + 0) := by rw [← N.res b, hr, h4]
      have fr := R.free F (n := 8) h2 h3 (by simp [Sh.size])
      have cnt := R.cnt c1 l1 h2
      have rg : Own.inRange 64 false (vs.length : Int) = true := by rw [in_iff]; simp; omega
      simp only [Option.bind_some, r3, rg, ite_true]
      refine .word N R (w := BitVec.ofNat 64 l1.cnt) ⟨_, rfl, rg, by rw [r5]; simp⟩ (fun f => ?_)
      simp only [Code.eval, hb]
      split
      · rename_i e; rw [hb] at e
        rcases e with e | ⟨e1, e2⟩
        · exact (fr e).elim
        · simp [u64] at e1
      · rw [u64_canon]; exact congrArg (fun w => Code.Res.val [w] m) r6
  case «at» i j =>
    split at h <;> try simp at h
    rename_i vr t a x hv hx
    obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4, ro⟩, b1, _⟩ := N.var hv
    obtain ⟨_, g1, ⟨n, rfl, hn, g2⟩, bx, _⟩ := N.var hx
    obtain ⟨rfl, rfl, hsh⟩ := Loc.leads.arr F h3
    simp only [Own.leaf, h1, g1, V.span, at_cont]
    cases r1 : cont s.mem c1 with
    | none => trivial
    | some vv =>
    obtain ⟨y, r3, r4⟩ := R.says c1 l1 _ h2 r1 _ _ _ h3
    obtain ⟨vs, rfl, r5, r6⟩ := r4.2 rfl
    have cnt := R.cnt c1 l1 h2
    have fr := R.free F (n := 8) h2 h3 (by simp [Sh.size])
    have hn' : n.toNat < 2 ^ 64 := by rw [in_iff] at hn; simp at hn; omega
    have xw : Adr.at env x = BitVec.ofNat 64 n.toNat := by
      rw [g2]; rw [in_iff] at hn; simp at hn
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
    have xn : (Adr.at env x).toNat = n.toNat := by rw [xw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn']
    simp only [Option.bind_some, r3]
    have lead : ∀ (_ : t.isArr = false) (_ : n.toNat < vs.length), l1.leads Λ [.elem (0 + n.toNat)] t (8 + (0 + n.toNat) * t.size Λ + 0) := fun ht hc =>
      ⟨by rw [hsh]; simp only [way, ht, Bool.false_eq_true, ite_false, way_nil, Option.map_some], by show 0 + n.toNat < l1.cnt; omega⟩
    have old : (match K.elems.lookup (a, x, t.size Λ) with
        | some w => if t.isArr then none else some (((.ptr vr t, some (.var w, 0)), K, env.length, c) : Ds × Kn × Nat × Code.Exp)
        | none => none) = some (δ, K', n', c') → SeqOk Λ L Z Q d s.mem Γ ρ env m c δ K' n' c'
          (if n.toNat < vs.length then (.ok (.ptr c1 [.elem (0 + n.toNat)]), s) else (.stop, s)) := by
      intro h
      split at h <;> try simp at h
      rename_i w e
      obtain ⟨ht, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨k1, _, _, c2, l2, t2, q1, q2, q3, q4, q5, q6⟩ := N.elems _ _ _ _ (lookup_mem e)
      -- the array found then and this one have one address, and so one length
      have : l2.cnt = l1.cnt := by
        obtain ⟨v2, e2⟩ := Option.isSome_iff_exists.1 q2
        obtain ⟨y2, _, z2⟩ := R.says c2 l2 v2 q1 e2 [] (.arr t2) 0 ⟨by rw [q3, way_nil], trivial⟩
        obtain ⟨_, _, _, z3⟩ := z2.2 rfl
        rw [Nat.add_zero, ← q4, h4, r6] at z3
        have := congrArg BitVec.toNat z3
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cnt, Nat.mod_eq_of_lt (R.cnt c2 l2 q1)] at this
        exact this.symm
      have hc : n.toNat < vs.length := by omega
      rw [ite_eq_left hc]
      refine .still N R ⟨⟨c1, _, l1, _, rfl, h2, lead ht hc, ?_, ro⟩, k1⟩
      rw [at_zero]; show Code.look env w = _
      have e8 : BitVec.ofNat 64 l2.base = BitVec.ofNat 64 l1.base := by rw [← q4, h4, Nat.add_zero]
      rw [q6, xn, Nat.add_assoc, ← ofNat_add, e8, ofNat_add]; congr 1; simp only [Nat.zero_add, Nat.add_zero]
    split at h
    · rename_i ck a' x' t1 k1 a1 e t2 k2 x1 z t3 k3 b o r
      split at h
      · rename_i hc0
        obtain ⟨ht, e1, e2, rfl, e3, rfl, rfl, e4, rfl, rfl, rfl, rfl⟩ := hc0
        simp at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have ha : ∀ b, K.res b = a → b.eval env = BitVec.ofNat 64 (l1.base + 0) := fun b hr => by rw [← N.res b, hr, h4]
        have hi : ∀ b, K.res b = x → b.eval env = BitVec.ofNat 64 n.toNat := fun b hr => by rw [← N.res b, hr, xw]
        have lk : (ld m (a'.eval env) 8).toNat = l1.cnt := by rw [ha a' e1, r6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cnt]
        have ix : (x'.eval env).toNat = n.toNat := by rw [hi x' e2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn']
        have fr' : ¬ Z.k.owns (a'.eval env) 8 := by rw [ha a' e1]; exact fr
        by_cases hc : n.toNat < vs.length
        · simp only [hc, ite_true]
          have w0 : ∀ f, Code.eval Z.k Q (f + 1) env m (.within ck a' x') = .val [] m := fun f => by
            simp only [Code.eval, fr', ite_false, lk, ix, ← r5, hc, ite_true]
          have w1 : ∀ f, Code.eval Z.k Q (f + 1) (env ++ []) m (.arith .wadd u64 k1 a1 (.lit 8)) = .val [BitVec.ofNat 64 (l1.base + 8)] m := fun f => by
            simp only [Code.eval, Op.fails, Op.run, Bool.false_eq_true, ite_false, List.append_nil, ha a1 e3]
            exact congrArg (fun w => Code.Res.val [w] m) ((add_word _ _).trans (ofNat_add _ 8))
          have bl : Below env.length x1 := N.below (by rw [e4]; exact bx)
          have w2 : ∀ f, Code.eval Z.k Q (f + 1) (env ++ [BitVec.ofNat 64 (l1.base + 8)]) m (.arith .wmul u64 k2 x1 (.lit (BitVec.ofNat 64 (t.size Λ)))) = .val [BitVec.ofNat 64 (n.toNat * t.size Λ)] m := fun f => by
            simp only [Code.eval, Op.fails, Op.run, Bool.false_eq_true, ite_false, eval_more bl, hi x1 e4]
            exact congrArg (fun w => Code.Res.val [w] m) ((mul_word _ _).trans (ofNat_mul _ _))
          have w3 : ∀ f, Code.eval Z.k Q (f + 1) (env ++ [BitVec.ofNat 64 (l1.base + 8)] ++ [BitVec.ofNat 64 (n.toNat * t.size Λ)]) m (.arith .wadd u64 k3 (.var env.length) (.var (env.length + 1))) =
              .val [BitVec.ofNat 64 (l1.base + 8 + n.toNat * t.size Λ)] m := fun f => by
            simp only [Code.eval, Op.fails, Op.run, Bool.false_eq_true, ite_false]
            refine congrArg (fun w => Code.Res.val [w] m) ((add_word _ _).trans ?_)
            simp only [Code.Atom.eval, Code.look, List.append_assoc]
            simp [List.getElem?_append_right, ofNat_add]
          have here : Code.look (env ++ [BitVec.ofNat 64 (l1.base + 8), BitVec.ofNat 64 (n.toNat * t.size Λ), BitVec.ofNat 64 (l1.base + 8 + n.toNat * t.size Λ)]) (env.length + 2) = BitVec.ofNat 64 (l1.base + 8 + n.toNat * t.size Λ) := by
            simp [Code.look, List.getElem?_append_right]
          have N' : Known Λ L s.mem Γ ρ { K with elems := ((a, x, t.size Λ), env.length + 2) :: K.elems }
              (env ++ [BitVec.ofNat 64 (l1.base + 8), BitVec.ofNat 64 (n.toNat * t.size Λ), BitVec.ofNat 64 (l1.base + 8 + n.toNat * t.size Λ)]) m := by
            refine ⟨(N.more _).vars, (N.more _).sums, (N.more _).ptrs, fun a2 x2 z2 i2 hy => ?_⟩
            simp only [List.mem_cons] at hy
            rcases hy with e | hy
            · simp only [Prod.mk.injEq] at e; obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
              refine ⟨by simp, by rw [List.length_append]; exact b1.more, by rw [List.length_append]; exact bx.more, c1, l1, t, h2, by rw [r1]; rfl, hsh, by rw [at_more b1, h4, Nat.add_zero], ?_, ?_⟩
              · rw [at_more bx, xn]; omega
              · rw [at_more bx, xn, here]
            · exact (N.more _).elems a2 x2 z2 i2 hy
          refine ⟨L, [_, _, _], m, .refl, by simp, N'.push ⟨⟨c1, _, l1, _, rfl, h2, lead ht hc, ?_, ro⟩, by simp [Below]⟩, R, .refl,
            Runs.trans (Runs.one w0) (Runs.trans (ws := [_]) (Runs.one w1) (Runs.trans (ws := [_]) (Runs.one (by simpa using w2)) (Runs.one (ws := [BitVec.ofNat 64 (l1.base + 8 + n.toNat * t.size Λ)]) (by simpa using w3))))⟩
          rw [at_zero]; refine here.trans ?_
          congr 1; simp only [Nat.zero_add, Nat.add_zero]; omega
        · simp only [hc, ite_false]
          refine .stops (bad_failed ck) (fun f => ?_)
          simp only [Code.eval, fr', ite_false, lk, ix, ← r5, hc]
      · exact old h
    · exact old h

end Ki.Join
