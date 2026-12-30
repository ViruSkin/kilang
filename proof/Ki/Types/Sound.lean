import Ki.Types.Core
/-!
# A program whose types are right never takes one thing for another

`checked_never_stuck`: if `Prog.check` says yes, no function, called with arguments of the types it asks for, in a memory that is as
its types say, is ever `stuck`, after any number of steps, whatever a world answers that keeps to the types itself (`World.Good`).
-/
namespace Ki.Types

/-- Where the way p from a value of type t leads, as the types say. -/
def T.way (D : Decls) : T → List Step → Option T
  | t, [] => some t
  | .data k, .part g i :: p => match (D.parts k g).bind (·[i]?) with | some t => t.way D p | none => none
  | .arr t, .elem _ :: p => t.way D p
  | _, _ => none

/-- Value v is of the type, where the cells of the memory have the types Σ. -/
inductive Has (P : Prog) (M : List T) : V → T → Prop where
  | int : inRange w s n = true → Has P M (.int n) (.num w s)
  | bit : Has P M (.bit b) .bool
  | unit : Has P M .unit .unit
  | flt : Has P M (.flt n) (.float w)
  | data : P.D.parts k g = some ts → vs.length = ts.length → (∀ (i : Nat) v t, vs[i]? = some v → ts[i]? = some t → Has P M v t) → Has P M (.data g vs) (.data k)
  | arr : (∀ (i : Nat) v, vs[i]? = some v → Has P M v t) → Has P M (.arr vs) (.arr t)
  | ptr {c : Nat} : u.to = some t → M[c]? = some t0 → t0.way P.D p = some t → Has P M (.ptr c p) u
  | cut {c : Nat} : u.to = some (.arr t) → M[c]? = some t0 → t0.way P.D p = some (.arr t) → Has P M (.cut c p o n) u
  | fn {f k : Nat} : P.fns[f]? = some g → P.D.fns[k]? = some g.sig → Has P M (.fn f) (.fn k)

def Mem (P : Prog) (M : List T) (m : List V) : Prop := M.length = m.length ∧ ∀ (c : Nat) v t, m[c]? = some v → M[c]? = some t → Has P M v t
def All (P : Prog) (M : List T) (vs : List V) (ts : List T) : Prop := vs.length = ts.length ∧ ∀ (i : Nat) v t, vs[i]? = some v → ts[i]? = some t → Has P M v t
/-- There are more cells now, and those of before have the types they had. -/
def Ext (M N : List T) : Prop := ∀ (c : Nat) t, M[c]? = some t → N[c]? = some t

/-- The world keeps to the types: what it answers is of the type asked for, and it leaves the memory as the types say. -/
def World.Good (P : Prog) (W : World) : Prop :=
  ∀ n k vs t m M ts v m', primOk P k ts t = true → All P M vs ts → Mem P M m → W n k vs t m = some (v, m') → ∃ N, Ext M N ∧ Mem P N m' ∧ Has P N v t

def Fits (P : Prog) (M : List T) (t : T) (L : Option (List T)) (R : List T) : Res → Prop
  | .ok v => Has P M v t
  | .err u v => u ∈ R ∧ Has P M v u
  | .again vs => ∃ ts, L = some ts ∧ All P M vs ts
  | .stuck => False
  | _ => True

/-- What is reached is of the type, and so is the memory. -/
def Good (P : Prog) (M : List T) (t : T) (L : Option (List T)) (R : List T) (r : Res × St) : Prop :=
  ∃ N, Ext M N ∧ Mem P N r.2.mem ∧ Fits P N t L R r.1

variable {P : Prog} {M N : List T}

theorem Ext.refl : Ext M M := fun _ _ h => h
theorem Ext.trans {K : List T} (a : Ext M N) (b : Ext N K) : Ext M K := fun c t h => b c t (a c t h)
theorem Ext.push {t : T} : Ext M (M ++ [t]) := by
  intro c u h
  have : c < M.length := by simp only [List.getElem?_eq_some_iff] at h; exact h.1
  simpa [List.getElem?_append_left this] using h

theorem Has.ext (h : Has P M v t) (e : Ext M N) : Has P N v t := by
  induction h with
  | int h => exact .int h
  | bit => exact .bit
  | unit => exact .unit
  | flt => exact .flt
  | data a b _ ih => exact .data a b ih
  | arr _ ih => exact .arr ih
  | ptr a b c => exact .ptr a (e _ _ b) c
  | cut a b c => exact .cut a (e _ _ b) c
  | fn a b => exact .fn a b

theorem All.ext (h : All P M vs ts) (e : Ext M N) : All P N vs ts := ⟨h.1, fun i v t a b => (h.2 i v t a b).ext e⟩

theorem All.nil : All P M [] [] := ⟨rfl, by simp⟩
theorem All.cons (a : Has P M v t) (b : All P M vs ts) : All P M (v :: vs) (t :: ts) := by
  refine ⟨by simp [b.1], fun i => ?_⟩
  cases i with
  | zero => intro v' t' h1 h2; simp at h1 h2; subst h1 h2; exact a
  | succ i => intro v' t' h1 h2; simp at h1 h2; exact b.2 i _ _ h1 h2
theorem All.append (a : All P M vs ts) (b : All P M us ss) : All P M (vs ++ us) (ts ++ ss) := by
  refine ⟨by simp [a.1, b.1], fun i v t h1 h2 => ?_⟩
  by_cases h : i < vs.length
  · rw [List.getElem?_append_left h] at h1
    rw [List.getElem?_append_left (a.1 ▸ h)] at h2
    exact a.2 i v t h1 h2
  · rw [List.getElem?_append_right (by omega)] at h1
    rw [List.getElem?_append_right (by have := a.1; omega), ← a.1] at h2
    exact b.2 _ v t h1 h2

/-- A variable that has a type has a value of it. -/
theorem All.get {i : Nat} (h : All P M ρ Γ) (g : Γ[i]? = some t) : ∃ v, ρ[i]? = some v ∧ Has P M v t := by
  have : i < ρ.length := by have := (List.getElem?_eq_some_iff.1 g).1; have := h.1; omega
  exact ⟨ρ[i], List.getElem?_eq_getElem this, h.2 i _ t (List.getElem?_eq_getElem this) g⟩

theorem All.pick (h : All P M ρ Γ) : ∀ {js ts}, picks Γ js = some ts → ∃ vs, pick ρ js = some vs ∧ All P M vs ts
  | [], ts, g => by simp [picks] at g; subst g; exact ⟨[], rfl, .nil⟩
  | j :: js, ts, g => by
    simp only [picks] at g
    split at g <;> simp at g
    next t us h1 h2 =>
      obtain ⟨v, a, b⟩ := h.get h1
      obtain ⟨vs, c, d⟩ := h.pick h2
      exact ⟨v :: vs, by simp [Ki.Types.pick, a, c], g ▸ .cons b d⟩

/-! ### What a value of a type looks like -/

theorem Has.num (h : Has P M v (.num w s)) : ∃ n, v = .int n ∧ inRange w s n = true := by
  cases h with
  | int h => exact ⟨_, rfl, h⟩
  | ptr a _ _ | cut a _ _ => simp [T.to] at a
theorem Has.bool (h : Has P M v .bool) : ∃ b, v = .bit b := by
  cases h with
  | bit => exact ⟨_, rfl⟩
  | ptr a _ _ | cut a _ _ => simp [T.to] at a
theorem Has.elems (h : Has P M v (.arr t)) : ∃ vs, v = .arr vs ∧ ∀ (i : Nat) w, vs[i]? = some w → Has P M w t := by
  cases h with
  | arr h => exact ⟨_, rfl, h⟩
  | ptr a _ _ | cut a _ _ => simp [T.to] at a
theorem Has.made (h : Has P M v (.data k)) : ∃ g vs ts, v = .data g vs ∧ P.D.parts k g = some ts ∧ All P M vs ts := by
  cases h with
  | data a b c => exact ⟨_, _, _, rfl, a, b, c⟩
  | ptr a _ _ | cut a _ _ => simp [T.to] at a
theorem Has.func (h : Has P M v (.fn k)) : ∃ f g, v = .fn f ∧ P.fns[f]? = some g ∧ P.D.fns[k]? = some g.sig := by
  cases h with
  | fn a b => exact ⟨_, _, rfl, a, b⟩
  | ptr a _ _ | cut a _ _ => simp [T.to] at a
/-- Place p of cell c holds a value of type t. -/
def Leads (P : Prog) (M : List T) (c : Nat) (p : List Step) (t : T) : Prop := ∃ t0, M[c]? = some t0 ∧ t0.way P.D p = some t
theorem Has.point (h : Has P M v u) (hu : u.to = some t) :
    (∃ c p, v = .ptr c p ∧ Leads P M c p t) ∨ (∃ c p o n t', v = .cut c p o n ∧ t = .arr t' ∧ Leads P M c p t) := by
  cases h with
  | ptr a b c => rw [a] at hu; cases hu; exact .inl ⟨_, _, rfl, _, b, c⟩
  | cut a b c => rw [a] at hu; cases hu; exact .inr ⟨_, _, _, _, _, rfl, rfl, _, b, c⟩
  | _ => simp [T.to] at hu
theorem Has.toPtr (h : Leads P M c p t) (hu : u.to = some t) : Has P M (.ptr c p) u := .ptr hu h.choose_spec.1 h.choose_spec.2
theorem Has.toCut (h : Leads P M c p (.arr t)) (hu : u.to = some (.arr t)) : Has P M (.cut c p o n) u := .cut hu h.choose_spec.1 h.choose_spec.2

/-! ### Ways -/

theorem nth_eq (vs : List V) (i : Nat) (p : List Step) : V.nth vs i p = (vs[i]?).bind (·.at p) := by
  induction vs generalizing i with
  | nil => simp [V.nth]
  | cons v vs ih => cases i <;> simp [V.nth, ih]

theorem at_has : ∀ {p v t u w}, Has P M v t → t.way P.D p = some u → v.at p = some w → Has P M w u
  | [], v, t, u, w, h, a, b => by simp [T.way] at a; simp [V.at] at b; subst a b; exact h
  | s :: p, v, t, u, w, h, a, b => by
    cases t <;> cases s <;> simp only [T.way] at a <;> try (simp at a; done)
    next t i =>
      obtain ⟨vs, rfl, hv⟩ := h.elems
      simp only [V.at, nth_eq, Option.bind_eq_some_iff] at b
      obtain ⟨v', h1, h2⟩ := b
      exact at_has (hv i v' h1) a h2
    next k g i =>
      obtain ⟨g', vs, ts, rfl, h1, h2⟩ := h.made
      simp only [V.at, nth_eq] at b
      split at b
      next e =>
        subst e
        rw [h1] at a
        obtain ⟨v', h3, h4⟩ := Option.bind_eq_some_iff.1 b
        split at a
        · next t' h5 => exact at_has (h2.2 i v' t' h3 h5) a h4
        · simp at a
      next => simp at b

theorem put_has : ∀ {p v t u x w}, Has P M v t → t.way P.D p = some u → Has P M x u → v.put p x = some w → Has P M w t
  | [], v, t, u, x, w, h, a, hx, b => by simp [T.way] at a; simp [V.put] at b; subst a b; exact hx
  | s :: p, v, t, u, x, w, h, a, hx, b => by
    cases t <;> cases s <;> simp only [T.way] at a <;> try (simp at a; done)
    next t i =>
      obtain ⟨vs, rfl, h1⟩ := h.elems
      simp only [V.put] at b
      split at b <;> simp at b
      next v' hv =>
        obtain ⟨w', hw, rfl⟩ := b
        refine .arr fun j v2 a1 => ?_
        by_cases e : i = j
        · subst e
          have hl := (List.getElem?_eq_some_iff.1 hv).1
          simp [hl] at a1; subst a1
          exact put_has (h1 i v' hv) a hx hw
        · rw [List.getElem?_set_ne e] at a1; exact h1 j v2 a1
    next k g i =>
      obtain ⟨g', vs, ts, rfl, h1, h2⟩ := h.made
      simp only [V.put] at b
      split at b
      next e =>
        subst e
        rw [h1] at a
        split at a
        next t' ht =>
          split at b <;> simp at b
          next v' hv =>
            obtain ⟨w', hw, rfl⟩ := b
            refine .data h1 (by simp [h2.1]) fun j v2 t2 a1 a2 => ?_
            by_cases e : i = j
            · subst e
              have hl := (List.getElem?_eq_some_iff.1 hv).1
              simp [hl] at a1
              have : t' = t2 := by simpa [a2] using ht.symm
              subst this a1
              exact put_has (h2.2 i v' t' hv ht) a hx hw
            · rw [List.getElem?_set_ne e] at a1; exact h2.2 j v2 t2 a1 a2
        next => simp at a
      next => simp at b

theorem way_append (D : Decls) : ∀ {p t u q}, T.way D t p = some u → t.way D (p ++ q) = u.way D q
  | [], t, u, q, h => by simp [T.way] at h; subst h; rfl
  | s :: p, t, u, q, h => by
    cases t <;> cases s <;> simp only [T.way, List.cons_append] at h ⊢ <;> try (simp at h; done)
    · exact way_append D h
    · split at h
      · next h1 => exact way_append D h
      · simp at h

theorem St.at_has {s : St} {c : Nat} (hm : Mem P M s.mem) (l : Leads P M c p t) (g : s.at c p = some v) : Has P M v t := by
  obtain ⟨t0, h, w⟩ := l
  simp only [St.at] at g
  cases hv : s.mem[c]? with
  | none => simp [hv] at g
  | some v0 => simp [hv] at g; exact Ki.Types.at_has (hm.2 c v0 t0 hv h) w g

theorem St.put_mem {s s' : St} {c : Nat} (hm : Mem P M s.mem) (l : Leads P M c p t) (hx : Has P M x t) (g : s.put c p x = some s') :
    Mem P M s'.mem := by
  obtain ⟨t0, h, w⟩ := l
  simp only [St.put, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at g
  obtain ⟨v0, hv, w0, hw, rfl⟩ := g
  refine ⟨by simp [hm.1], fun c' v' t' a1 a2 => ?_⟩
  by_cases e : c = c'
  · subst e
    have hl := (List.getElem?_eq_some_iff.1 hv).1
    simp [List.getElem?_set, hl] at a1; subst a1
    rw [h] at a2; cases a2
    exact put_has (hm.2 c v0 t0 hv h) w hx hw
  · simp only [List.getElem?_set_ne e] at a1; exact hm.2 c' v' t' a1 a2

theorem Mem.push (hm : Mem P M m) (h : Has P M v t) : Mem P (M ++ [t]) (m ++ [v]) := by
  refine ⟨by simp [hm.1], fun c w u a b => ?_⟩
  by_cases hc : c < m.length
  · rw [List.getElem?_append_left hc] at a
    rw [List.getElem?_append_left (hm.1 ▸ hc)] at b
    exact (hm.2 c w u a b).ext .push
  · rw [List.getElem?_append_right (by omega)] at a
    rw [List.getElem?_append_right (by have := hm.1; omega), hm.1] at b
    cases e : c - m.length with
    | zero => simp [e] at a b; subst a b; exact h.ext .push
    | succ k => simp [e] at a

/-! ### Numbers -/

theorem wrap_in (w : Nat) (s : Bool) (n : Int) : inRange w s (wrap w s n) = true := by
  have h1 : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have h2 : (2 : Int) ^ w ≤ 2 * half w := by
    unfold half
    cases w with
    | zero => decide
    | succ k => simp [Int.pow_succ]; omega
  cases s
  · simp [inRange, wrap, Int.emod_nonneg _ (Int.ne_of_gt h1), Int.emod_lt_of_pos _ h1]
  · have a := Int.emod_nonneg (n + half w) (Int.ne_of_gt h1)
    have b := Int.emod_lt_of_pos (n + half w) h1
    simp only [inRange, wrap, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem arith_in (h : arith o w s x y = some n) : inRange w s n = true := by
  have fit : ∀ {k : Int}, (if inRange w s k then some k else none) = some n → inRange w s n = true := by
    intro k h; split at h <;> simp at h; subst h; assumption
  cases o <;> simp only [arith] at h <;> first
    | exact fit h
    | (split at h; · simp at h
       · exact fit h)
    | (simp only [Option.some.injEq] at h; subst h; exact wrap_in ..)

/-! ### Steps with nothing inside -/

theorem Good.same {r : Res} {s : St} (hm : Mem P M s.mem) (h : Fits P M t L R r) : Good P M t L R (r, s) := ⟨M, .refl, hm, h⟩

/-- What a value that is a pointer to an array says of it. -/
theorem span_has {s : St} (hm : Mem P M s.mem) (h : Has P M v u) (hu : u.to = some (.arr t)) :
    v.span s = some none ∨ ∃ c p o n, v.span s = some (some (c, p, o, n)) ∧ Leads P M c p (.arr t) := by
  rcases h.point hu with ⟨c, p, rfl, l⟩ | ⟨c, p, o, n, t', rfl, _, l⟩
  · simp only [V.span]
    cases g : s.at c p with
    | none => exact .inl rfl
    | some x => obtain ⟨vs, rfl, _⟩ := (St.at_has hm l g).elems; exact .inr ⟨_, _, _, _, rfl, l⟩
  · exact .inr ⟨_, _, _, _, rfl, l⟩

theorem has_new {s : St} (hm : Mem P M s.mem) (h : Has P M v t) (hu : u.to = some t) : Good P M u L R (s.new v) := by
  refine ⟨M ++ [t], .push, hm.push h, ?_⟩
  exact .ptr hu (t0 := t) (by rw [← hm.1]; simp) (by simp [T.way])

theorem Leads.elem (h : Leads P M c p (.arr t)) : Leads P M c (p ++ [.elem i]) t := by
  obtain ⟨t0, a, b⟩ := h; exact ⟨t0, a, by rw [way_append _ b]; simp [T.way]⟩
theorem Leads.part {ts : List T} {i : Nat} (h : Leads P M c p (.data k)) (g : P.D.parts k n = some ts) (e : ts[i]? = some t) :
    Leads P M c (p ++ [.part n i]) t := by
  obtain ⟨t0, a, b⟩ := h; exact ⟨t0, a, by rw [way_append _ b]; simp [T.way, g, e]⟩

theorem leaf_good {W : World} (hW : W.Good P) {s : St} (hρ : All P M ρ Γ) (hm : Mem P M s.mem) (h : inferLeaf P Γ l = some t) :
    Good P M t L R (leaf W ρ s l) := by
  cases l with
  | var i => obtain ⟨v, a, b⟩ := hρ.get h; simp only [leaf, a]; exact .same hm b
  | lit w g n => simp only [inferLeaf] at h; split at h <;> simp at h; subst h; exact .same hm (.int (by assumption))
  | bit b => simp [inferLeaf] at h; subst h; exact .same hm .bit
  | unit => simp [inferLeaf] at h; subst h; exact .same hm .unit
  | fn f k =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next a b h1 h2 => obtain ⟨h3, rfl⟩ := h; exact .same hm (.fn h1 (h3 ▸ h2))
  | ar o w g i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next c =>
      subst h; simp at c
      obtain ⟨x, a, hx⟩ := hρ.get c.1; obtain ⟨y, b, hy⟩ := hρ.get c.2
      obtain ⟨x, rfl, _⟩ := hx.num; obtain ⟨y, rfl, _⟩ := hy.num
      simp only [leaf, a, b]
      split
      · next n e => exact .same hm (.int (arith_in e))
      · exact .same hm trivial
  | cmp o w g i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next c =>
      subst h; simp at c
      obtain ⟨x, a, hx⟩ := hρ.get c.1; obtain ⟨y, b, hy⟩ := hρ.get c.2
      obtain ⟨x, rfl, _⟩ := hx.num; obtain ⟨y, rfl, _⟩ := hy.num
      simp only [leaf, a, b]; exact .same hm .bit
  | eqb o i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next c =>
      subst h; simp at c
      obtain ⟨x, a, hx⟩ := hρ.get c.1; obtain ⟨y, b, hy⟩ := hρ.get c.2
      obtain ⟨x, rfl⟩ := hx.bool; obtain ⟨y, rfl⟩ := hy.bool
      simp only [leaf, a, b]; exact .same hm .bit
  | cast chk w g w' g' i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next c =>
      subst h
      obtain ⟨x, a, hx⟩ := hρ.get c
      obtain ⟨x, rfl, _⟩ := hx.num
      simp only [leaf, a]
      split
      · split
        · next e => exact .same hm (.int e)
        · exact .same hm trivial
      · exact .same hm (.int (wrap_in ..))
  | b2n w g i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next c =>
      subst h
      obtain ⟨x, a, hx⟩ := hρ.get c
      obtain ⟨x, rfl⟩ := hx.bool
      simp only [leaf, a]; exact .same hm (.int (wrap_in ..))
  | prim k js u =>
    simp only [inferLeaf] at h
    split at h
    · next ts c =>
      split at h <;> simp at h
      next ok =>
        subst h
        obtain ⟨vs, a, b⟩ := hρ.pick c
        simp only [leaf, a]
        cases e : W s.asked k vs u s.mem with
        | none => exact .same hm trivial
        | some r =>
          obtain ⟨v, m'⟩ := r
          obtain ⟨N, x, y, z⟩ := hW _ _ _ _ _ _ _ _ _ ok b hm e
          exact ⟨N, x, y, z⟩
    · simp at h
  | mk k g js =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next ps ts h1 h2 =>
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨vs, a, b⟩ := hρ.pick h2
      simp only [leaf, a]; exact .same hm (.data h1 b.1 b.2)
  | lend u i =>
    have : ∃ t0 t', Γ[i]? = some t0 ∧ t0.to = some t' ∧ t = .ref u t' := by
      simp only [inferLeaf] at h
      split at h <;> simp at h
      next h1 => exact ⟨_, _, h1, rfl, h.2.symm⟩
      next h1 => exact ⟨_, _, h1, rfl, h.symm⟩
    obtain ⟨t0, t', h1, h2, rfl⟩ := this
    obtain ⟨x, a, hx⟩ := hρ.get h1
    rcases hx.point h2 with ⟨c, p, rfl, l⟩ | ⟨c, p, o, n, t2, rfl, rfl, l⟩
    · simp only [leaf, a]; exact .same hm (.toPtr l rfl)
    · simp only [leaf, a]; exact .same hm (.toCut l rfl)
  | new own i =>
    simp only [inferLeaf] at h
    split at h
    · next t' h1 =>
      split at h <;> simp at h
      obtain ⟨x, a, hx⟩ := hρ.get h1
      simp only [leaf, a]
      exact has_new hm hx (by subst h; cases own <;> rfl)
    · simp at h
  | newArr own i j =>
    simp only [inferLeaf] at h
    split at h
    · next t' h1 h2 =>
      split at h <;> simp at h
      obtain ⟨x, a, hx⟩ := hρ.get h1; obtain ⟨y, b, hy⟩ := hρ.get h2
      obtain ⟨x, rfl, _⟩ := hx.num
      simp only [leaf, a, b]
      refine has_new hm (t := .arr t') (.arr fun i v e => ?_) (by subst h; cases own <;> rfl)
      obtain ⟨_, rfl⟩ := by simpa [List.getElem?_replicate] using e
      exact hy
    · simp at h
  | arrOf u js =>
    simp only [inferLeaf] at h
    split at h
    · next ts h1 =>
      split at h <;> simp at h
      next c =>
        simp at c
        obtain ⟨vs, a, b⟩ := hρ.pick h1
        simp only [leaf, a]
        refine has_new hm (t := .arr u) (.arr fun i v e => ?_) (by subst h; rfl)
        have hl : i < ts.length := by have := (List.getElem?_eq_some_iff.1 e).1; have := b.1; omega
        have := b.2 i v _ e (List.getElem?_eq_getElem hl)
        rwa [c.2 _ (List.getElem_mem hl)] at this
    · simp at h
  | str bs =>
    simp [inferLeaf] at h; subst h
    refine has_new hm (t := .arr (.num 8 false)) (.arr fun i v e => ?_) rfl
    simp only [List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨b, _, rfl⟩ := e
    refine .int ?_
    have := b.toNat_lt
    simp [inRange]; omega
  | load i =>
    simp only [inferLeaf] at h
    split at h
    · next t' h1 =>
      split at h <;> simp at h
      next hs =>
      subst h
      obtain ⟨u, g, gu⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨x, a, hx⟩ := hρ.get g
      rcases hx.point gu with ⟨c, p, rfl, l⟩ | ⟨c, p, o, n, t2, rfl, rfl, l⟩
      · simp only [leaf, a]
        split
        · next v ev => exact .same hm (St.at_has hm l ev)
        · exact .same hm trivial
      · simp [T.sized] at hs
    · simp at h
  | store i j =>
    simp only [inferLeaf] at h
    split at h
    · next t1 u1 h1 h2 =>
      split at h <;> simp at h
      next c =>
        simp at c; obtain ⟨rfl, hs⟩ := c; subst h
        obtain ⟨x, a, hx⟩ := hρ.get h1; obtain ⟨y, b, hy⟩ := hρ.get h2
        rcases hx.point rfl with ⟨c, p, rfl, l⟩ | ⟨c, p, o, n, t2, rfl, rfl, l⟩
        · simp only [leaf, a, b]
          split
          · next s' es => exact ⟨M, .refl, St.put_mem hm l hy es, .unit⟩
          · exact .same hm trivial
        · simp [T.sized] at hs
    · simp at h
  | swap i j =>
    simp only [inferLeaf] at h
    split at h
    · next t1 u1 h1 h2 =>
      split at h <;> simp at h
      next c =>
        simp at c; obtain ⟨rfl, hs⟩ := c; subst h
        obtain ⟨x, a, hx⟩ := hρ.get h1; obtain ⟨y, b, hy⟩ := hρ.get h2
        rcases hx.point rfl with ⟨c, p, rfl, l⟩ | ⟨c, p, o, n, t2, rfl, rfl, l⟩
        · simp only [leaf, a, b]
          split
          · next w s' ew es => exact ⟨M, .refl, St.put_mem hm l hy es, St.at_has hm l ew⟩
          · exact .same hm trivial
        · simp [T.sized] at hs
    · simp at h
  | field i f =>
    simp only [inferLeaf] at h
    split at h
    · next u k h1 =>
      simp [Option.bind_eq_some_iff] at h
      obtain ⟨ts, h2, t', h3, rfl⟩ := h
      obtain ⟨x, a, hx⟩ := hρ.get h1
      rcases hx.point rfl with ⟨c, p, rfl, l⟩ | ⟨c, p, o, n, t2, rfl, e, l⟩
      · simp only [leaf, a]; exact .same hm (.toPtr (l.part h2 h3) rfl)
      · simp at e
    · simp at h
  | «at» i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next u t' h1 h2 =>
      subst h
      obtain ⟨x, a, hx⟩ := hρ.get h1; obtain ⟨y, b, hy⟩ := hρ.get h2
      obtain ⟨y, rfl, _⟩ := hy.num
      rcases span_has hm hx rfl with e | ⟨c, p, o, n, e, l⟩ <;> simp only [leaf, a, b, e]
      · exact .same hm trivial
      · split
        · exact .same hm (.toPtr l.elem rfl)
        · exact .same hm trivial
  | len i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next t' h1 =>
      subst h
      obtain ⟨u, g, gu⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨x, a, hx⟩ := hρ.get g
      rcases span_has hm hx gu with e | ⟨c, p, o, n, e, l⟩ <;> simp only [leaf, a, e]
      · exact .same hm trivial
      · split
        · next hr => exact .same hm (.int hr)
        · exact .same hm trivial
  | slice i j k =>
    simp only [inferLeaf] at h
    split at h
    · next u t' h1 =>
      split at h <;> simp at h
      next c =>
      subst h; simp at c
      obtain ⟨x, a, hx⟩ := hρ.get h1; obtain ⟨y, b, hy⟩ := hρ.get c.1; obtain ⟨z, d, hz⟩ := hρ.get c.2
      obtain ⟨y, rfl, _⟩ := hy.num; obtain ⟨z, rfl, _⟩ := hz.num
      rcases span_has hm hx rfl with e | ⟨c, p, o, n, e, l⟩ <;> simp only [leaf, a, b, d, e]
      · exact .same hm trivial
      · split
        · exact .same hm (.toCut l rfl)
        · exact .same hm trivial
    · simp at h
  | grow i j k =>
    simp only [inferLeaf] at h
    split at h
    · next t' h1 =>
      split at h <;> simp at h
      next c =>
      subst h; simp at c
      obtain ⟨x, a, hx⟩ := hρ.get h1; obtain ⟨y, b, hy⟩ := hρ.get c.1; obtain ⟨z, d, hz⟩ := hρ.get c.2
      obtain ⟨y, rfl, _⟩ := hy.num
      rcases hx.point rfl with ⟨c, p, rfl, l⟩ | ⟨c, p, o, n, t2, rfl, e, l⟩ <;> simp only [leaf, a, b, d]
      · cases g : s.at c p with
        | none => exact .same hm trivial
        | some v =>
          obtain ⟨vs, rfl, hv⟩ := (St.at_has hm l g).elems
          dsimp only
          split
          · next s' es =>
            refine ⟨M, .refl, St.put_mem hm l (.arr fun i v ei => ?_) es, .unit⟩
            by_cases hi : i < vs.length
            · rw [List.getElem?_append_left hi] at ei; exact hv i v ei
            · rw [List.getElem?_append_right (by omega)] at ei
              obtain ⟨_, rfl⟩ := by simpa [List.getElem?_replicate] using ei
              exact hz
          · exact .same hm trivial
      · exact .same hm trivial
    · simp at h

/-! ### Programs -/

theorem Good.from {r : Res × St} (e : Ext M N) (h : Good P N t L R r) : Good P M t L R r := by
  obtain ⟨K, a, b, c⟩ := h; exact ⟨K, e.trans a, b, c⟩

theorem same_eq (h : same a b = some t) : a = some t ∧ b = some t := by
  unfold same at h; split at h
  · split at h <;> simp at h; next c => subst h c; exact ⟨rfl, rfl⟩
  · simp at h

theorem all_in {R es : List T} (h : es.all (R.contains ·) = true) : ∀ u ∈ es, u ∈ R := by
  intro u hu; simpa using (List.all_eq_true.1 h) u hu

/-- The arm that is taken, and that it has the type of the whole. -/
theorem arm_has : ∀ (arms : Arms) {vs : List (List T)} {d : Option T} {w g ts}, inferArms P Γ L R w t d vs arms = true → vs[g]? = some ts →
    (∃ b, arms.get g = some (some b) ∧ infer P (ts.map w ++ Γ) L R b = some t) ∨ (arms.get g = some none ∧ d = some t)
  | .nil, vs, d, w, g, ts, h, e => by cases vs <;> simp [inferArms] at h e
  | .arm b r, vs, d, w, g, ts, h, e => by
    cases vs with
    | nil => simp at e
    | cons u vs =>
      simp [inferArms] at h
      cases g with
      | zero => simp at e; subst e; exact .inl ⟨b, rfl, h.1⟩
      | succ g => simp at e; simpa [Arms.get] using arm_has r h.2 e
  | .skip r, vs, d, w, g, ts, h, e => by
    cases vs with
    | nil => simp at e
    | cons u vs =>
      simp [inferArms] at h
      cases g with
      | zero => exact .inr ⟨rfl, h.1⟩
      | succ g => simp at e; simpa [Arms.get] using arm_has r h.2 e

/-- References to the parts of a value that lies in place p. -/
theorem parts_seen {ts : List T} (l : Leads P M c p (.data k)) (g : P.D.parts k n = some ts) :
    All P M ((List.range ts.length).map fun i => .ptr c (p ++ [.part n i])) (ts.map (.ref u)) := by
  refine ⟨by simp, fun i v t a b => ?_⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at a b
  obtain ⟨j, a, rfl⟩ := a; obtain ⟨t', b, rfl⟩ := b
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 a
  simp at e; subst e
  exact .toPtr (l.part g b) rfl

theorem parts_of {D : Decls} (h : D.datas[k]? = some vs) (g : D.parts k n = some ts) : vs.toList[n]? = some ts := by
  simpa [Decls.parts, h] using g

theorem all_good {W : World} (hW : W.Good P) (hP : P.check = true) : ∀ n,
    (∀ ρ s e M Γ L R t, infer P Γ L R e = some t → All P M ρ Γ → Mem P M s.mem → Good P M t L R (eval P W n ρ s e)) ∧
    (∀ ρ s vs b M Γ ts R t L, infer P (ts ++ Γ) (some ts) R b = some t → All P M ρ Γ → All P M vs ts → Mem P M s.mem → Good P M t L R (rounds P W n ρ s vs b)) ∧
    (∀ s f vs g M L, P.fns[f]? = some g → All P M vs g.sig.ps → Mem P M s.mem → Good P M g.sig.out L g.sig.errs (run P W n s f vs)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun ρ s e M Γ L R t h hρ hm => ?_, fun ρ s vs b M Γ ts R t L h hρ hv hm => ?_, fun s f vs g M L h hv hm => ?_⟩
    · rw [eval]; exact .same hm trivial
    · rw [rounds]; exact .same hm trivial
    · rw [run]; exact .same hm trivial
  | succ n ih =>
    obtain ⟨ev, ro, ru⟩ := ih
    refine ⟨fun ρ s e M Γ L R t h hρ hm => ?_, fun ρ s vs b M Γ ts R t L h hρ hv hm => ?_, fun s f vs g M L h hv hm => ?_⟩
    · cases e with
      | leaf l => simp only [infer] at h; simp only [eval]; exact leaf_good hW hρ hm h
      | bind a b =>
        simp only [infer] at h
        split at h
        · next u h1 =>
          simp only [eval]
          have g := ev ρ s a M Γ none R u h1 hρ hm
          generalize eval P W n ρ s a = r at g
          obtain ⟨N, x, y, z⟩ := g
          obtain ⟨r, s'⟩ := r
          cases r with
          | ok v => exact .from x (ev _ _ _ _ _ _ _ _ h (.cons z (hρ.ext x)) y)
          | again vs => obtain ⟨_, a, _⟩ := z; simp at a
          | stuck => exact z.elim
          | err u v => exact ⟨N, x, y, z⟩
          | _ => exact ⟨N, x, y, trivial⟩
        · simp at h
      | ite i a b =>
        simp only [infer] at h
        split at h
        · next c =>
          obtain ⟨h1, h2⟩ := same_eq h
          obtain ⟨v, g, hv⟩ := hρ.get c
          obtain ⟨v, rfl⟩ := hv.bool
          simp only [eval, g]
          cases v
          · exact ev _ _ _ _ _ _ _ _ h2 hρ hm
          · exact ev _ _ _ _ _ _ _ _ h1 hρ hm
        · simp at h
      | loop js b =>
        simp only [infer] at h
        split at h
        · next ts c =>
          obtain ⟨vs, g, hv⟩ := hρ.pick c
          simp only [eval, g]
          exact ro _ _ _ _ _ _ _ _ _ _ h hρ hv hm
        · simp at h
      | recur js u =>
        simp only [infer] at h
        split at h
        · next ts us c =>
          split at h <;> simp at h
          next e =>
            subst e
            obtain ⟨vs, g, hv⟩ := hρ.pick c
            simp only [eval, g]
            exact .same hm ⟨_, rfl, hv⟩
        · simp at h
      | call f js =>
        simp only [infer] at h
        split at h
        · next g ts c1 c2 =>
          split at h <;> simp at h
          next e =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at e
            obtain ⟨vs, a, hv⟩ := hρ.pick c2
            simp only [eval, a]
            obtain ⟨N, x, y, z⟩ := ru s f vs g M L c1 (e.1 ▸ hv) hm
            refine ⟨N, x, y, ?_⟩
            subst h
            generalize (run P W n s f vs).1 = r at z ⊢
            cases r <;> try exact z
            exact ⟨all_in e.2 _ z.1, z.2⟩
        · simp at h
      | callv i js =>
        simp only [infer] at h
        split at h
        · next k ts c1 c2 =>
          split at h
          · next g c3 =>
            split at h <;> simp at h
            next e =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at e
              obtain ⟨vs, a, hv⟩ := hρ.pick c2
              obtain ⟨w, b, hw⟩ := hρ.get c1
              obtain ⟨f, g', rfl, d1, d2⟩ := hw.func
              rw [c3] at d2; cases d2
              simp only [eval, a, b]
              obtain ⟨N, x, y, z⟩ := ru s f vs g' M L d1 (e.1 ▸ hv) hm
              refine ⟨N, x, y, ?_⟩
              subst h
              generalize (run P W n s f vs).1 = r at z ⊢
              cases r <;> try exact z
              exact ⟨all_in e.2 _ z.1, z.2⟩
          · simp at h
        · simp at h
      | sw r i arms d t' =>
        simp only [infer] at h
        split at h
        · next k c =>
          split at h
          · simp at h
          · next hr =>
            simp at hr; subst hr
            split at h
            · next vs c2 =>
              split at h <;> simp at h
              next h' =>
              subst h
              obtain ⟨w, b, hw⟩ := hρ.get c
              obtain ⟨g, us, ts, rfl, d1, d2⟩ := hw.made
              simp only [eval, b]
              rcases arm_has arms h' (parts_of c2 d1) with ⟨b', e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [e1]
              · exact ev _ _ _ _ _ _ _ _ e2 (.append (by simpa using d2) hρ) hm
              · exact ev _ _ _ _ _ _ _ _ e2 hρ hm
            · simp at h
        · next u k c =>
          split at h
          · next hr =>
            subst hr
            split at h
            · next vs c2 =>
              split at h <;> simp at h
              next h' =>
              subst h
              obtain ⟨w, b, hw⟩ := hρ.get c
              rcases hw.point rfl with ⟨c', p, rfl, l⟩ | ⟨c', p, o, m, t2, rfl, e, l⟩
              · simp only [eval, b]
                cases e : s.at c' p with
                | none => exact .same hm trivial
                | some w =>
                  obtain ⟨g, us, ts, rfl, d1, d2⟩ := (St.at_has hm l e).made
                  dsimp only
                  rcases arm_has arms h' (parts_of c2 d1) with ⟨b', e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [e1]
                  · refine ev _ _ _ _ _ _ _ _ e2 (.append ?_ hρ) hm
                    rw [d2.1]; exact parts_seen l d1
                  · exact ev _ _ _ _ _ _ _ _ e2 hρ hm
              · simp at e
            · simp at h
          · simp at h
        · simp at h
      | raise i u t' =>
        simp only [infer] at h
        split at h <;> simp at h
        next c =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          obtain ⟨v, g, hv⟩ := hρ.get c.1
          simp only [eval, g]
          exact .same hm ⟨by simpa using c.2, hv⟩
      | «try» u a b =>
        simp only [infer] at h
        obtain ⟨h1, h2⟩ := same_eq h
        simp only [eval]
        have g := ev ρ s a M Γ none (u :: R) t h1 hρ hm
        generalize eval P W n ρ s a = r at g
        obtain ⟨N, x, y, z⟩ := g
        obtain ⟨r, s'⟩ := r
        cases r with
        | ok v => exact ⟨N, x, y, z⟩
        | again vs => obtain ⟨_, a, _⟩ := z; simp at a
        | stuck => exact z.elim
        | err u' v =>
          dsimp only
          split
          · next e => subst e; exact .from x (ev _ _ _ _ _ _ _ _ h2 (.cons z.2 (hρ.ext x)) y)
          · next e => exact ⟨N, x, y, by simpa [e] using z.1, z.2⟩
        | _ => exact ⟨N, x, y, trivial⟩
      | halt u => simp only [eval]; exact .same hm trivial
    · simp only [rounds]
      have g := ev (vs ++ ρ) s b M (ts ++ Γ) (some ts) R t h (hv.append hρ) hm
      generalize eval P W n (vs ++ ρ) s b = r at g
      obtain ⟨N, x, y, z⟩ := g
      obtain ⟨r, s'⟩ := r
      cases r with
      | ok v => exact ⟨N, x, y, z⟩
      | again us => obtain ⟨_, a, b'⟩ := z; cases a; exact .from x (ro _ _ _ _ _ _ _ _ _ _ h (hρ.ext x) b' y)
      | stuck => exact z.elim
      | err u v => exact ⟨N, x, y, z⟩
      | _ => exact ⟨N, x, y, trivial⟩
    · simp only [run, h]
      have hg : infer P g.sig.ps none g.sig.errs g.body = some g.sig.out := by
        have := (Array.all_eq_true_iff_forall_mem.1 hP) g (Array.mem_of_getElem? h)
        simpa using this
      have g' := ev vs s g.body M _ _ _ _ hg hv hm
      generalize eval P W n vs s g.body = r at g'
      obtain ⟨N, x, y, z⟩ := g'
      obtain ⟨r, s'⟩ := r
      cases r with
      | ok v => exact ⟨N, x, y, z⟩
      | again us => obtain ⟨_, a, _⟩ := z; simp at a
      | stuck => exact z.elim
      | err u v => exact ⟨N, x, y, z⟩
      | _ => exact ⟨N, x, y, trivial⟩

/-- **A program that `Prog.check` accepts never takes one thing for another**: function f, called with values of the types it asks for in a
memory that is as its types M say, is not `stuck` after any number of steps, in any world that keeps to the types; and what it gives is of
the type it says. -/
theorem checked_never_stuck {W : World} (hP : P.check = true) (hW : W.Good P) (n : Nat) (s : St) (f : Nat) (g : Fn) (vs : List V)
    (hf : P.fns[f]? = some g) (hv : All P M vs g.sig.ps) (hm : Mem P M s.mem) :
    (run P W n s f vs).1 ≠ .stuck ∧ ∀ v, (run P W n s f vs).1 = .ok v → ∃ N, Ext M N ∧ Has P N v g.sig.out := by
  obtain ⟨N, x, _, z⟩ := (all_good hW hP n).2.2 s f vs g M none hf hv hm
  refine ⟨fun e => by rw [e] at z; exact z, fun v e => ⟨N, x, by rw [e] at z; exact z⟩⟩

/-- There is a world that keeps to the types: one that always ends the program. So the theorem speaks of something. -/
theorem world_there : ∃ W : World, W.Good P := ⟨fun _ _ _ _ _ => none, by intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp at h⟩
end Ki.Types
