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

variable {Λ : Lays} {L : Map}

/-- The value v is what is said of a variable. -/
def Stands (Λ : Lays) (L : Map) (env : List W) (δ : Ds) (v : V) : Prop := match δ.2 with
  | some x => Enc Λ L δ.1 v (Adr.at env x) ∧ Below env.length x.1
  | none => δ.1 = .unit → v = .unit

structure Known (Λ : Lays) (L : Map) (Γ : List Ds) (ρ : List V) (K : Kn) (env : List W) (m : Mem) : Prop where
  vars : ∀ (i : Nat) (δ : Ds), Γ[i]? = some δ → ∃ v, ρ[i]? = some v ∧ Stands Λ L env δ v
  sums : ∀ i x, (i, x) ∈ K.sums → i < env.length ∧ Below env.length x.1 ∧ Code.look env i = Adr.at env x
  ptrs : ∀ x i u, (x, i, u) ∈ K.ptrs → i < env.length ∧ Below env.length x.1 ∧ ∃ c l p o, L c = some l ∧ l.leads Λ p (.ptr u) o ∧
    Adr.at env x = BitVec.ofNat 64 (l.base + o) ∧ Code.look env i = ld m (BitVec.ofNat 64 (l.base + o)) 8

variable {Γ : List Ds} {ρ : List V} {K : Kn} {env : List W} {m m' : Mem}

theorem Stands.more {δ : Ds} {v : V} (h : Stands Λ L env δ v) (ws : List W) : Stands Λ L (env ++ ws) δ v := by
  obtain ⟨t, x⟩ := δ
  cases x with
  | none => exact h
  | some x => exact ⟨by simp only [at_more h.2]; exact h.1, by rw [List.length_append]; exact h.2.more⟩

theorem look_more' {i : Nat} (h : i < env.length) (ws : List W) : Code.look (env ++ ws) i = Code.look env i := eval_more (a := .var i) h

theorem Known.more (N : Known Λ L Γ ρ K env m) (ws : List W) : Known Λ L Γ ρ K (env ++ ws) m where
  vars i δ h := let ⟨v, a, b⟩ := N.vars i δ h; ⟨v, a, b.more ws⟩
  sums i x h := by
    obtain ⟨a, b, c⟩ := N.sums i x h
    exact ⟨by rw [List.length_append]; omega, by rw [List.length_append]; exact b.more, by rw [look_more' a, at_more b, c]⟩
  ptrs x i u h := by
    obtain ⟨a, b, c, l, p, o, h1, h2, h3, h4⟩ := N.ptrs x i u h
    exact ⟨by rw [List.length_append]; omega, by rw [List.length_append]; exact b.more, c, l, p, o, h1, h2, by rw [at_more b, h3], by rw [look_more' a, h4]⟩

theorem Known.moves (N : Known Λ L Γ ρ K env m) (M : Moves Λ L m m') : Known Λ L Γ ρ K env m' where
  vars := N.vars
  sums := N.sums
  ptrs x i u h := by
    obtain ⟨a, b, c, l, p, o, h1, h2, h3, h4⟩ := N.ptrs x i u h
    exact ⟨a, b, c, l, p, o, h1, h2, h3, by rw [h4, M.ptr c l p u o h1 h2]⟩

theorem Known.push (N : Known Λ L Γ ρ K env m) {δ : Ds} {v : V} (h : Stands Λ L env δ v) : Known Λ L (δ :: Γ) (v :: ρ) K env m :=
  ⟨fun i δ' e => by
    cases i with
    | zero => simp at e; subst e; exact ⟨v, rfl, h⟩
    | succ i => simp at e; simpa using N.vars i δ' e, N.sums, N.ptrs⟩

theorem lookup_mem {α β} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (x, y) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e; simp at h; subst h; have := eq_of_beq e; subst this; simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem Known.res (N : Known Λ L Γ ρ K env m) (a : Code.Atom) : Adr.at env (K.res a) = a.eval env := by
  cases a with
  | lit w => exact at_zero
  | var i =>
    simp only [Kn.res]
    cases h : K.sums.lookup i with
    | none => exact at_zero
    | some x => exact (N.sums i x (lookup_mem h)).2.2.symm

theorem Known.below (N : Known Λ L Γ ρ K env m) {a : Code.Atom} (h : Below env.length (K.res a).1) : Below env.length a := by
  cases a with
  | lit w => trivial
  | var i =>
    simp only [Kn.res] at h
    cases e : K.sums.lookup i with
    | none => simpa [e] using h
    | some x => exact (N.sums i x (lookup_mem e)).1

theorem Known.var (N : Known Λ L Γ ρ K env m) {i : Nat} {t : Sh} {x : Adr} (h : var Γ i = some (t, x)) :
    ∃ v, ρ[i]? = some v ∧ Enc Λ L t v (Adr.at env x) ∧ Below env.length x.1 ∧ t.word = true := by
  simp only [Join.var] at h
  split at h
  · split at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v, a, b⟩ := N.vars _ _ (by assumption)
    exact ⟨v, a, b.1, b.2, by assumption⟩
  · simp at h

theorem Known.is (N : Known Λ L Γ ρ K env m) {i : Nat} {t : Sh} {a : Code.Atom} (h : isAt K Γ i t a = true) : ∃ v, ρ[i]? = some v ∧ Enc Λ L t v (a.eval env) ∧ t.word = true := by
  simp only [isAt, decide_eq_true_eq] at h
  obtain ⟨v, h1, h2, _, h3⟩ := N.var h
  rw [N.res] at h2; exact ⟨v, h1, h2, h3⟩

/-! ### Running ahead -/

theorem Known.base {D : Nat} {mem : List Cell} (N : Known Λ L Γ ρ K env m) (R : Rep Λ L D mem m) {t : Sh} {x : Adr} (h : (t, x) ∈ bases Γ K) :
    Below env.length x.1 ∧ ∃ c l p o, L c = some l ∧ l.leads Λ p t o ∧ Adr.at env x = BitVec.ofNat 64 (l.base + o) := by
  simp only [bases, List.mem_append, List.mem_filterMap, List.mem_map] at h
  rcases h with ⟨δ, h1, h2⟩ | ⟨⟨y, i, u⟩, h1, h2⟩
  · obtain ⟨i, h1⟩ := List.mem_iff_getElem?.1 h1
    split at h2 <;> simp at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨v, _, ⟨c, p, l, o, _, a, b, e⟩, h4⟩ := N.vars _ _ h1
    exact ⟨h4, c, l, p, o, a, b, e⟩
  · simp at h2; obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨a, _, c, l, p, o, h3, h4, _, h6⟩ := N.ptrs _ _ _ h1
    obtain ⟨v, _, _, _, _, hv⟩ := R c l h3
    obtain ⟨z, _, hz⟩ := hv _ _ _ h4
    obtain ⟨c', p', l', o', _, h7, h8, h9⟩ := (hz.1 u64 rfl).1
    refine ⟨a, c', l', p', o', h7, h8, ?_⟩
    rw [at_zero]
    show Code.look env i = _
    rw [h6, ← h9]; exact (Code.canon64 _ _).symm

theorem Known.ahead {D : Nat} {mem : List Cell} (N : Known Λ L Γ ρ K env m) (R : Rep Λ L D mem m) {x : Adr} {u : Sh} (h : ahead Λ Γ K x = some u) :
    Below env.length x.1 ∧ ∃ c l p o, L c = some l ∧ l.leads Λ p (.ptr u) o ∧ Adr.at env x = BitVec.ofNat 64 (l.base + o) := by
  simp only [Join.ahead] at h
  obtain ⟨⟨t, a, o⟩, h1, h2⟩ := List.exists_of_findSome?_eq_some h
  simp only at h2
  split at h2
  · rename_i hc; obtain ⟨rfl, hc⟩ := hc
    split at h2
    · split at h2
      · rename_i q hf _ u' r hw
        split at h2 <;> simp at h2
        rename_i ho; subst h2
        obtain ⟨b, c, l, p', o', h3, h4, h5⟩ := N.base R h1
        obtain ⟨x1, x2⟩ := x
        simp only at ho hc b h5 ⊢
        refine ⟨b, c, l, p' ++ q, o' + r, h3, ⟨way_append h4.1 hw, ?_⟩, ?_⟩
        · cases p' with
          | nil => cases q with
            | nil => trivial
            | cons s q =>
              -- (what is looked for never goes into an array)
              cases s with
              | part _ _ => trivial
              | elem i =>
                obtain ⟨t', _, rfl, _⟩ := way_elem hw
                simp [find] at hf
          | cons s p' => cases s <;> exact h4.2
        · have : Adr.at env (x1, x2) = Adr.at env (x1, o) + BitVec.ofNat 64 r := by
            simp only [Adr.at, BitVec.add_assoc, ofNat_add]; rw [show o + r = x2 from ho]
          rw [this, h5, ofNat_add, Nat.add_assoc]
      · simp at h2
    · simp at h2
  · simp at h2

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

theorem eat_ok {k : Stack} {Q : List Code.Fun} {D : Nat} {mem : List Cell} (F : Fits Λ) (G : Laid Λ L k) (R : Rep Λ L D mem m) : ∀ (c : Code.Exp) (K : Kn) (env : List W), Known Λ L Γ ρ K env m →
    ∀ K' n' c', eat Λ Γ K env.length c = (K', n', c') → ∃ ws, n' = (env ++ ws).length ∧ Known Λ L Γ ρ K' (env ++ ws) m ∧ Runs k Q env m c ws m c' := by
  intro c
  have stay : ∀ (c : Code.Exp) (K : Kn) (env : List W), Known Λ L Γ ρ K env m → ∀ K' n' c', (K, env.length, c) = (K', n', c') →
      ∃ ws, n' = (env ++ ws).length ∧ Known Λ L Γ ρ K' (env ++ ws) m ∧ Runs k Q env m c ws m c' := by
    intro c K env N K' n' c' e
    simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨[], by simp, by simpa using N, Runs.refl⟩
  induction c with
  | bind x r ihx ih =>
    clear ihx
    intro K env N K' n' c' h
    unfold eat at h
    split at h
    · -- an address with a number added
      rename_i t ck a o
      simp only at h
      split at h
      · rename_i hc; obtain ⟨rfl, hb, hq⟩ := hc
        obtain ⟨⟨t', y⟩, hy, hy'⟩ := List.any_eq_true.1 hb
        have hy' : y.1 = (K.res a).1 := by simpa using hy'
        have bl := (N.base R hy).1
        rw [hy'] at bl
        have hv : a.eval env + o = Adr.at env ((K.res a).1, (K.res a).2 + o.toNat) := by
          rw [← N.res a]; simp only [Adr.at, BitVec.add_assoc]; rw [← ofNat_add]; simp
        have N' : Known Λ L Γ ρ { K with sums := (env.length, (K.res a).1, (K.res a).2 + o.toNat) :: K.sums } (env ++ [a.eval env + o]) m :=
          ⟨(N.more _).vars, fun i x hx => by
            simp only [List.mem_cons] at hx
            rcases hx with e | hx
            · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
              refine ⟨by simp, by rw [List.length_append]; exact bl.more, ?_⟩
              rw [at_more (x := ((K.res a).1, (K.res a).2 + o.toNat)) bl, ← hv]; simp [Code.look]
            · exact (N.more _).sums i x hx, (N.more _).ptrs⟩
        obtain ⟨ws, h1, h2, h3⟩ := ih _ (env ++ [a.eval env + o]) N' K' n' c' (by simpa using h)
        refine ⟨[a.eval env + o] ++ ws, by simpa using h1, by simpa using h2, Runs.trans (Runs.one fun f => ?_) h3⟩
        simp only [Code.eval, Op.fails, Op.run, Bool.false_eq_true, ite_false, Code.Res.val.injEq, and_true, List.cons.injEq]
        exact add_word _ _
      · exact stay _ _ _ N _ _ _ h
    · -- a pointer
      rename_i t a
      split at h
      · rename_i u ha
        split at h
        · subst_vars
          obtain ⟨bl, c, l, p, o, h3, h4, h5⟩ := N.ahead R ha
          have hv : a.eval env = BitVec.ofNat 64 (l.base + o) := by rw [← N.res a]; exact h5
          have N' : Known Λ L Γ ρ (K.got (K.res a) env.length u) (env ++ [ld m (BitVec.ofNat 64 (l.base + o)) 8]) m := by
            unfold Kn.got
            split
            · rename_i j u' hj
              obtain ⟨b1, _, c', l', p', o', _, _, g3, g4⟩ := N.ptrs _ _ _ (lookup_mem hj)
              refine ⟨(N.more _).vars, fun i x hx => ?_, (N.more _).ptrs⟩
              simp only [List.mem_cons] at hx
              rcases hx with e | hx
              · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
                refine ⟨by simp, by simp only [Below, List.length_append]; omega, ?_⟩
                rw [at_zero]
                show _ = Code.look _ j
                rw [look_more' b1, g4, ← g3, h5]; simp [Code.look]
              · exact (N.more _).sums i x hx
            · refine ⟨(N.more _).vars, (N.more _).sums, fun x i w hx => ?_⟩
              simp only [List.mem_cons] at hx
              rcases hx with e | hx
              · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
                refine ⟨by simp, by rw [List.length_append]; exact bl.more, c, l, p, o, h3, h4, by rw [at_more bl, h5], by simp [Code.look]⟩
              · exact (N.more _).ptrs x i w hx
          obtain ⟨ws, h6, h7, h8⟩ := ih _ (env ++ [ld m (BitVec.ofNat 64 (l.base + o)) 8]) N' K' n' c' (by simpa using h)
          refine ⟨[ld m (BitVec.ofNat 64 (l.base + o)) 8] ++ ws, by simpa using h6, by simpa using h7, Runs.trans (Runs.one fun f => ?_) h8⟩
          have fr := G.free F (n := 8) h3 h4 (by simp [Sh.size])
          simp only [Code.eval, hv]
          have nw : ¬ (k.owns (BitVec.ofNat 64 (l.base + o)) u64.bytes ∨ (u64.top = 0 ∧ 2 ≤ (ld m (BitVec.ofNat 64 (l.base + o)) 1).toNat)) := by
            rintro (e | e)
            · exact fr e
            · simp [u64] at e
          split
          · rename_i e; rw [hv] at e; exact (nw e).elim
          · rw [u64_canon]; rfl
        · exact stay _ _ _ N _ _ _ h
      · exact stay _ _ _ N _ _ _ h
    · exact stay _ _ _ N _ _ _ h
  | _ => intro K env N K' n' c' h; exact stay _ _ _ N _ _ _ (by simpa only [eat] using h)

/-! ### One step -/

/-- What the program came to (r), against what the code c does: it goes on as c' with n' words, or stops too. -/
def SeqOk (Λ : Lays) (L : Map) (k : Stack) (Q : List Code.Fun) (D : Nat) (Γ : List Ds) (ρ : List V) (env : List W) (m : Mem) (c : Code.Exp) (δ : Ds) (K' : Kn) (n' : Nat) (c' : Code.Exp) (r : Own.Res × St) : Prop :=
  match r.1 with
  | .ok v => ∃ ws m', n' = (env ++ ws).length ∧ Known Λ L (δ :: Γ) (v :: ρ) K' (env ++ ws) m' ∧ Rep Λ L D r.2.mem m' ∧ Moves Λ L m m' ∧ Runs k Q env m c ws m' c'
  | .stop => ∃ q, Bad q ∧ Goes k Q env m c q
  | .out => True
  | _ => False

variable {k : Stack} {Q : List Code.Fun} {D : Nat}

theorem SeqOk.word {s : St} {x c' : Code.Exp} {t : Sh} {v : V} {w : W} (N : Known Λ L Γ ρ K env m) (R : Rep Λ L D s.mem m) (e : Enc Λ L t v w)
    (h : ∀ f, Code.eval k Q (f + 1) env m x = .val [w] m) : SeqOk Λ L k Q D Γ ρ env m (.bind x c') (t, some (.var env.length, 0)) K (env.length + 1) c' (.ok v, s) :=
  ⟨[w], m, by simp, (N.more _).push ⟨by have := at_new (env := env) (ws := [w]) (i := 0) (w := w) rfl; rw [Nat.add_zero] at this; rw [this]; exact e, by simp [Below]⟩, R, .refl, Runs.one h⟩

theorem SeqOk.still {s : St} {c : Code.Exp} {δ : Ds} {v : V} (N : Known Λ L Γ ρ K env m) (R : Rep Λ L D s.mem m) (e : Stands Λ L env δ v) :
    SeqOk Λ L k Q D Γ ρ env m c δ K env.length c (.ok v, s) := ⟨[], m, by simp, by simpa using N.push e, R, .refl, Runs.refl⟩

theorem SeqOk.stops {s : St} {x c' r : Code.Exp} {δ : Ds} {n' : Nat} {K' : Kn} {q : Code.Res} (b : Bad q) (h : ∀ f, Code.eval k Q (f + 1) env m x = q) :
    SeqOk Λ L k Q D Γ ρ env m (.bind x r) δ K' n' c' (.stop, s) := ⟨q, b, (Goes.one h).bad b⟩

theorem bit_val {b : Bool} : tru.val (if b then 1 else 0) = (b.toNat : Int) := by cases b <;> decide

theorem leaf_ok {P : Own.Prog} {World : Own.World} {θ : List Nat} {N' : Nat} {s : St} (F : Fits Λ) (G : Laid Λ L k) (N : Known Λ L Γ ρ K env m) (R : Rep Λ L D s.mem m) {c : Code.Exp} {l : Leaf}
    {δ : Ds} {n' : Nat} {c' : Code.Exp} (h : leaf Λ Γ K env.length c l = some (δ, n', c')) : SeqOk Λ L k Q D Γ ρ env m c δ K n' c' (Own.leaf P World θ N' ρ s l) := by
  have R0 := R
  cases l <;> simp only [leaf] at h <;> try (simp at h; done)
  case var i =>
    cases e : Γ[i]? with
    | none => simp [e] at h
    | some δ' =>
      simp [e] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨v, h1, h2⟩ := N.vars i _ e
      simp only [Own.leaf, h1]; exact .still N R h2
  case weak u r i =>
    cases e : Γ[i]? with
    | none => simp [e] at h
    | some δ' =>
      simp [e] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨v, h1, h2⟩ := N.vars i _ e
      simp only [Own.leaf, h1]; exact .still N R h2
  case lit w g n =>
    split at h <;> simp at h
    rename_i hw; obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Bool.and_eq_true] at hw
    exact .still N R ⟨⟨n, rfl, hw.2, at_zero⟩, trivial⟩
  case bit b =>
    simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact .still N R ⟨⟨b, rfl, at_zero⟩, trivial⟩
  case unit =>
    simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact .still N R (fun _ => rfl)
  case ar o w g i j =>
    split at h <;> try simp at h
    rename_i ck _ _ _
    obtain ⟨⟨hw, rfl, rfl, ha, hb⟩, rfl, rfl, rfl⟩ := h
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
    obtain ⟨⟨hw, rfl, rfl, ha, hb⟩, rfl, rfl, rfl⟩ := h
    obtain ⟨_, h1, ⟨x, rfl, hx, ex⟩, _⟩ := N.is ha
    obtain ⟨_, h2, ⟨y, rfl, hy, ey⟩, _⟩ := N.is hb
    simp only [Own.leaf, h1, h2]
    refine .word N R ⟨_, rfl, rfl⟩ (fun f => ?_)
    simp only [Code.eval, ex, ey, val_in hw hx, val_in hw hy, cmp_eq]
  case eqb o i j =>
    split at h <;> try simp at h
    · obtain ⟨⟨rfl, rfl, ha, hb⟩, rfl, rfl, rfl⟩ := h
      obtain ⟨_, h1, ⟨x, rfl, ex⟩, _⟩ := N.is ha
      obtain ⟨_, h2, ⟨y, rfl, ey⟩, _⟩ := N.is hb
      simp only [Own.leaf, h1, h2]
      refine .word N R ⟨_, rfl, rfl⟩ (fun f => ?_)
      simp only [Code.eval, ex, ey, bit_val, cmp_eq]
    · obtain ⟨⟨⟨rfl, rfl, hb⟩, rfl, ha⟩, rfl, rfl, rfl⟩ := h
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
      obtain ⟨⟨hc, hw, hw', rfl, rfl, ha⟩, rfl, rfl, rfl⟩ := h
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
    · obtain ⟨⟨hc, hw, hw', rfl, rfl, ha⟩, rfl, rfl, rfl⟩ := h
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
    · obtain ⟨⟨hw, rfl, rfl, ha⟩, rfl, rfl, rfl⟩ := h
      obtain ⟨_, h1, ⟨x, rfl, ex⟩, _⟩ := N.is ha
      obtain ⟨k1, k2⟩ := key x hw
      simp only [Own.leaf, h1, k1]
      refine .word N R ⟨_, rfl, k2, rfl⟩ (fun f => ?_)
      simp only [Code.eval, ex, bit_val, has_eq hw, k2, ite_true]; rfl
    · obtain ⟨⟨hw, rfl, rfl, ha⟩, rfl, rfl, rfl⟩ := h
      obtain ⟨_, h1, ⟨x, rfl, ex⟩, _⟩ := N.is ha
      obtain ⟨k1, k2⟩ := key x hw
      simp only [Own.leaf, h1, k1]
      refine .word N R ⟨_, rfl, k2, rfl⟩ (fun f => ?_)
      simp only [Code.eval, ex, bit_val, wrap_eq hw, k1]; rfl
  case load i =>
    split at h
    · rename_i t a hv
      split at h <;> try simp at h
      rename_i j u hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4⟩, _⟩ := N.var hv
      obtain ⟨b1, b2, c2, l2, p2, o2, g1, g2, g3, g4⟩ := N.ptrs _ _ _ (lookup_mem hp)
      obtain ⟨vv, hh, tt, r1, _, r2⟩ := R c1 l1 h2
      obtain ⟨x, r3, r4⟩ := r2 _ _ _ h3
      simp only [Own.leaf, h1, St.at, r1, Option.bind_some, r3]
      refine .still N R ⟨?_, b1⟩
      have := (r4.1 u64 rfl).1
      rw [u64_canon] at this
      rw [at_zero]; show Enc _ _ _ _ (Code.look env j)
      rw [g4, ← g3, h4]; exact this
    · rename_i t a hne hv
      split at h <;> try simp at h
      obtain ⟨⟨hf, hu, hr⟩, rfl, rfl, rfl⟩ := h
      rename_i u b r
      obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4⟩, _⟩ := N.var hv
      obtain ⟨vv, hh, tt, r1, _, r2⟩ := R c1 l1 h2
      obtain ⟨x, r3, r4⟩ := r2 _ _ _ h3
      have hb : b.eval env = BitVec.ofNat 64 (l1.base + o1) := by rw [← N.res b, hr, h4]
      obtain ⟨r5, r6⟩ := r4.1 u hu
      have fr := G.free F (n := u.bytes) h2 h3 (by rw [ty_size hu]; exact Nat.le_refl _)
      simp only [Own.leaf, h1, St.at, r1, Option.bind_some, r3]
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
    rename_i t a hv
    split at h <;> try simp at h
    rename_i j u hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4⟩, _⟩ := N.var hv
    obtain ⟨b1, b2, c2, l2, p2, o2, g1, g2, g3, g4⟩ := N.ptrs _ _ _ (lookup_mem hp)
    obtain ⟨vv, hh, tt, r1, _, r2⟩ := R c1 l1 h2
    obtain ⟨x, r3, r4⟩ := r2 _ _ _ h3
    have := (r4.1 u64 rfl).1
    rw [u64_canon] at this
    have this' : Enc Λ L (.ptr u) x (Adr.at env (.var j, 0)) := by
      rw [at_zero]; show Enc _ _ _ _ (Code.look env j)
      rw [g4, ← g3, h4]; exact this
    obtain ⟨c3, p3, l3, o3, rfl, q1⟩ := this
    simp only [Own.leaf, h1, St.at, r1, Option.bind_some, r3]
    exact .still N R ⟨this', b1⟩
  case store i j =>
    split at h <;> try simp at h
    rename_i t a u b v r hv
    obtain ⟨⟨hf, hu, hr, ha⟩, rfl, rfl, rfl⟩ := h
    obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4⟩, _⟩ := N.var hv
    obtain ⟨x, h5, h6, _⟩ := N.is ha
    have hb : b.eval env = BitVec.ofNat 64 (l1.base + o1) := by rw [← N.res b, hr, h4]
    obtain ⟨s', e1, e2, e3⟩ := Rep.put F G R h2 h3 hf hu h6
    have fr := G.free F (n := u.bytes) h2 h3 (by rw [ty_size hu]; exact Nat.le_refl _)
    simp only [Own.leaf, h1, h5, e1]
    refine ⟨[], _, by simp, ?_, e2, e3, Runs.one fun f => ?_⟩
    · simpa using (N.moves e3).push (δ := (.unit, none)) (v := .unit) (fun _ => rfl)
    · simp only [Code.eval, hb]
      split
      · rename_i e; rw [hb] at e; exact (fr e).elim
      · rfl
  case field i f =>
    split at h <;> try simp at h
    rename_i kk a o hv
    split at h <;> try simp at h
    rename_i t q hp
    obtain ⟨ht, rfl, rfl, rfl⟩ := h
    obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4⟩, h5, _⟩ := N.var hv
    simp only [Own.leaf, h1]
    refine .still N R ⟨⟨c1, _, l1, o1 + q, rfl, h2, ⟨way_append (r := q) h3.1 ?_, ?_⟩, ?_⟩, h5⟩
    · obtain ⟨ll, hl, hq⟩ := Option.bind_eq_some_iff.1 hp
      simp [way, hl, hq, ht, way_nil]
    · cases p1 with
      | nil => trivial
      | cons s p1 => cases s <;> exact h3.2
    · have : Adr.at env (a, o + q) = Adr.at env (a, o) + BitVec.ofNat 64 q := by simp only [Adr.at, BitVec.add_assoc, ofNat_add]
      rw [this, h4, ofNat_add, Nat.add_assoc]
  case len i =>
    split at h <;> try simp at h
    rename_i t a u b r hv
    obtain ⟨⟨rfl, hr⟩, rfl, rfl, rfl⟩ := h
    obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4⟩, _⟩ := N.var hv
    obtain ⟨vv, hh, tt, r1, _, r2⟩ := R c1 l1 h2
    obtain ⟨x, r3, r4⟩ := r2 _ _ _ h3
    obtain ⟨vs, rfl, r5, r6⟩ := r4.2 rfl
    obtain ⟨rfl, rfl, _⟩ := Loc.leads.arr F h3
    have hb : b.eval env = BitVec.ofNat 64 (l1.base + 0) := by rw [← N.res b, hr, h4]
    have fr := G.free F (n := 8) h2 h3 (by simp [Sh.size])
    have cnt := G.cnt c1 l1 h2
    have rg : Own.inRange 64 false (vs.length : Int) = true := by rw [in_iff]; simp; omega
    simp only [Own.leaf, h1, V.span, St.at, r1, Option.bind_some, r3, rg, ite_true]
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
    rename_i t a x ck a' x' t1 k1 a1 e t2 k2 x1 z t3 k3 b o r hv hx
    obtain ⟨⟨ht, e1, e2, rfl, e3, rfl, rfl, e4, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
    obtain ⟨_, h1, ⟨c1, p1, l1, o1, rfl, h2, h3, h4⟩, _⟩ := N.var hv
    obtain ⟨_, g1, ⟨n, rfl, hn, g2⟩, _⟩ := N.var hx
    obtain ⟨vv, hh, tt, r1, _, r2⟩ := R c1 l1 h2
    obtain ⟨y, r3, r4⟩ := r2 _ _ _ h3
    obtain ⟨vs, rfl, r5, r6⟩ := r4.2 rfl
    obtain ⟨rfl, rfl, hsh⟩ := Loc.leads.arr F h3
    have cnt := G.cnt c1 l1 h2
    have fr := G.free F (n := 8) h2 h3 (by simp [Sh.size])
    have ha : ∀ b, K.res b = a → b.eval env = BitVec.ofNat 64 (l1.base + 0) := fun b hr => by rw [← N.res b, hr, h4]
    have hi : ∀ b, K.res b = x → b.eval env = BitVec.ofNat 64 n.toNat := fun b hr => by
      rw [← N.res b, hr, g2]; rw [in_iff] at hn; simp at hn
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
    have hn' : n.toNat < 2 ^ 64 := by rw [in_iff] at hn; simp at hn; omega
    simp only [Own.leaf, h1, g1, V.span, St.at, r1, Option.bind_some, r3]
    have lk : (ld m (a'.eval env) 8).toNat = l1.cnt := by rw [ha a' e1, r6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cnt]
    have ix : (x'.eval env).toNat = n.toNat := by rw [hi x' e2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn']
    have fr' : ¬ k.owns (a'.eval env) 8 := by rw [ha a' e1]; exact fr
    by_cases hc : n.toNat < vs.length
    · simp only [hc, ite_true]
      have w0 : ∀ f, Code.eval k Q (f + 1) env m (.within ck a' x') = .val [] m := fun f => by
        simp only [Code.eval, fr', ite_false, lk, ix, ← r5, hc, ite_true]
      have big : l1.base + l1.size Λ ≤ 2 ^ 64 := G.top c1 l1 h2
      have lead : l1.leads Λ [.elem (0 + n.toNat)] t (8 + (0 + n.toNat) * t.size Λ + 0) :=
        ⟨by rw [hsh]; simp only [way, ht, Bool.false_eq_true, ite_false, way_nil, Option.map_some], by show 0 + n.toNat < l1.cnt; omega⟩
      have w1 : ∀ f, Code.eval k Q (f + 1) (env ++ []) m (.arith .wadd u64 k1 a1 (.lit 8)) = .val [BitVec.ofNat 64 (l1.base + 8)] m := fun f => by
        simp only [Code.eval, Op.fails, Op.run, Bool.false_eq_true, ite_false, List.append_nil, ha a1 e3]
        exact congrArg (fun w => Code.Res.val [w] m) ((add_word _ _).trans (ofNat_add _ 8))
      have bl : Below env.length x1 := N.below (by rw [e4]; exact (N.var hx).elim fun _ h => h.2.2.1)
      have w2 : ∀ f, Code.eval k Q (f + 1) (env ++ [BitVec.ofNat 64 (l1.base + 8)]) m (.arith .wmul u64 k2 x1 (.lit (BitVec.ofNat 64 (t.size Λ)))) = .val [BitVec.ofNat 64 (n.toNat * t.size Λ)] m := fun f => by
        simp only [Code.eval, Op.fails, Op.run, Bool.false_eq_true, ite_false, eval_more bl, hi x1 e4]
        exact congrArg (fun w => Code.Res.val [w] m) ((mul_word _ _).trans (ofNat_mul _ _))
      have w3 : ∀ f, Code.eval k Q (f + 1) (env ++ [BitVec.ofNat 64 (l1.base + 8)] ++ [BitVec.ofNat 64 (n.toNat * t.size Λ)]) m (.arith .wadd u64 k3 (.var env.length) (.var (env.length + 1))) =
          .val [BitVec.ofNat 64 (l1.base + 8 + n.toNat * t.size Λ)] m := fun f => by
        simp only [Code.eval, Op.fails, Op.run, Bool.false_eq_true, ite_false]
        refine congrArg (fun w => Code.Res.val [w] m) ((add_word _ _).trans ?_)
        simp only [Code.Atom.eval, Code.look, List.append_assoc]
        simp [List.getElem?_append_right, ofNat_add]
      refine ⟨[_, _, _], m, by simp, (N.more _).push ⟨⟨c1, _, l1, _, rfl, h2, lead, ?_⟩, by simp [Below]⟩, R, .refl,
        Runs.trans (Runs.one w0) (Runs.trans (ws := [_]) (Runs.one w1) (Runs.trans (ws := [_]) (Runs.one (by simpa using w2)) (Runs.one (ws := [BitVec.ofNat 64 (l1.base + 8 + n.toNat * t.size Λ)]) (by simpa using w3))))⟩
      rw [at_new (i := 2) (w := BitVec.ofNat 64 (l1.base + 8 + n.toNat * t.size Λ)) rfl]
      congr 1; simp only [Nat.zero_add, Nat.add_zero]; omega
    · simp only [hc, ite_false]
      refine .stops (bad_failed ck) (fun f => ?_)
      simp only [Code.eval, fr', ite_false, lk, ix, ← r5, hc]

end Ki.Join
