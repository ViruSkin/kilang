import Ki.Own.Steps
/-!
# A thread keeps to what it can reach

`evalT_local`: what a thread does depends only on what stands in the places it can reach (`Zone`), and only there does it change anything. Nothing of that needs types:
whatever a value leads to is within the zone, whatever is found there leads to within it, and what is new is the thread's own.
-/
namespace Ki.Own

/-- The outside of a value: what stands at its top, and how many parts it has. -/
def V.hd : V → V | .data g vs => .data g (List.replicate vs.length .unit) | .arr vs => .arr (List.replicate vs.length .unit) | v => v

theorem V.hd_ext : ∀ (v w : V), (∀ π, (v.at π).map hd = (w.at π).map hd) → v = w := by
  intro v
  have list : ∀ (vs ws : List V), vs.length = ws.length → (∀ x ∈ vs, ∀ w, (∀ π, (x.at π).map hd = (w.at π).map hd) → x = w) →
      (∀ (i : Nat) π, ((vs[i]?).bind (·.at π)).map hd = ((ws[i]?).bind (·.at π)).map hd) → vs = ws := by
    intro vs ws hl ih h
    apply List.ext_getElem hl
    intro i h1 h2
    refine ih _ (List.getElem_mem h1) _ fun π => ?_
    have := h i π
    simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this
  intro w h
  have h0 := h []
  simp only [V.at, Option.map_some, Option.some.injEq] at h0
  match v, w with
  | .data g vs, w =>
    cases w <;> simp [V.hd] at h0
    next g' ws =>
    obtain ⟨rfl, h0⟩ := h0
    rw [list vs ws h0 (fun x hx w h => V.hd_ext x w h) (fun i π => by have := h (.part g i :: π); simpa [V.at, nth_eq] using this)]
  | .arr vs, w =>
    cases w <;> simp [V.hd] at h0
    next ws =>
    rw [list vs ws h0 (fun x hx w h => V.hd_ext x w h) (fun i π => by have := h (.elem i :: π); simpa [V.at, nth_eq] using this)]
  | .int _, w | .bit _, w | .unit, w | .flt _, w | .ptr .., w | .cut .., w | .fn _, w => cases w <;> simp_all [V.hd]
termination_by v => sizeOf v
decreasing_by all_goals (have := List.sizeOf_lt_of_mem hx; simp_wf; omega)

theorem put_in : ∀ {π q : List Step} {v x w : V}, v.put (π ++ q) x = some w → w.at π = (v.at π).bind (·.put q x)
  | [], q, v, x, w, h => by simp only [List.nil_append] at h; simp [V.at, h]
  | s :: π, q, v, x, w, h => by
    cases v <;> cases s <;> simp only [V.put, List.cons_append] at h <;> try simp at h
    all_goals
      split at h <;> simp at h
      next vs i v' hv =>
      first
        | obtain ⟨rfl, z, h2, rfl⟩ := h
        | obtain ⟨z, h2, rfl⟩ := h
      have hl := (List.getElem?_eq_some_iff.1 hv).1
      simp only [V.at, ite_true, nth_eq, List.getElem?_set_self hl, Option.bind_some, hv]
      exact put_in h2
theorem put_there (h : V.put v p x = some w) : ∃ u, v.at p = some u := by
  have h1 := (put_at h).1 []
  have h2 := put_in (π := p) (q := []) (v := v) (x := x) (w := w) (by simpa using h)
  cases e : v.at p with
  | none => rw [List.append_nil] at h1; rw [h1, e] at h2; simp [V.at] at h2
  | some u => exact ⟨u, rfl⟩
/-- Beside and above p only what is at p or under it changes. -/
theorem put_hd : ∀ {p π : List Step} {v x w : V}, v.put p x = some w → ¬ p <+: π → (w.at π).map V.hd = (v.at π).map V.hd := by
  intro p π v x w h n
  by_cases a : π <+: p
  · obtain ⟨q, rfl⟩ := a
    have q0 : q ≠ [] := by rintro rfl; simp at n
    rw [put_in h]
    obtain ⟨u, hu⟩ := put_there h
    rw [at_append] at hu
    cases e : v.at π with
    | none => simp [e] at hu
    | some y =>
      have := put_in h
      simp only [Option.bind_some]
      cases q with
      | nil => exact absurd rfl q0
      | cons s q =>
        rw [e] at hu; simp only [Option.bind_some] at hu
        cases y <;> cases s <;> simp only [V.at, reduceCtorEq] at hu
        all_goals
          first
            | (split at hu
               · next g vs g' i hg =>
                 subst hg
                 rw [nth_eq, Option.bind_eq_some_iff] at hu
                 obtain ⟨z, h1, h2⟩ := hu
                 obtain ⟨z', h3⟩ := put_some x (v := z) (p := q) (by rw [h2]; rfl)
                 simp [V.put, h1, h3, V.hd]
               · simp at hu)
            | (rw [nth_eq, Option.bind_eq_some_iff] at hu
               obtain ⟨z, h1, h2⟩ := hu
               obtain ⟨z', h3⟩ := put_some x (v := z) (p := q) (by rw [h2]; rfl)
               simp [V.put, h1, h3, V.hd])
  · rw [put_apart h n a]

/-- The places a thread can reach: Z, and whatever cells it makes, from `start` on. The regions of the program around it are the first d. -/
structure Zone where
  Z : Nat → List Step → Prop
  start : Nat
  d : Nat
  ext : ∀ c π π', Z c π → Z c (π ++ π')
  own : ∀ c π, start ≤ c → Z c π

variable (O : Zone)

/-- All that v leads to is there. -/
def Zone.In (v : V) : Prop := ∀ π p c ρ, v.at π = some p → Cov p c ρ → O.Z c ρ
def Zone.InR : Res → Prop | .ok v | .err _ v => O.In v | .again vs => ∀ v ∈ vs, O.In v | _ => True

/-- The effects among what happened. -/
def St.effs (s : St) : List String := s.did.filterMap fun | .eff e => some e | _ => none
def frame (k : Cell) : Nat × T := (k.home, k.ty)

/-- Two states that are the same for the thread. -/
structure Zone.Alike (s1 s2 : St) : Prop where
  at_ : ∀ c π, O.Z c π → look s1.mem c π = look s2.mem c π
  sh : s1.mem.map frame = s2.mem.map frame
  asked : s1.asked = s2.asked
/-- What the thread finds leads to where it can go. -/
def Zone.Closed (m : Mem) : Prop := ∀ c π p, O.Z c π → look m c π = some p → ∀ c' ρ, Cov p c' ρ → O.Z c' ρ
/-- Nothing that was there before the thread is of a region of its own. -/
def Zone.Old (m : Mem) : Prop := O.start ≤ m.length ∧ ∀ (c : Nat) k, c < O.start → m[c]? = some k → k.v.isSome → k.home ≤ O.d
/-- What the thread leaves alone. -/
structure Zone.Kept (m m' : Mem) : Prop where
  hd : ∀ c π, ¬ O.Z c π → (look m' c π).map V.hd = (look m c π).map V.hd
  fr : ∀ (c : Nat) k, m[c]? = some k → ∃ k', m'[c]? = some k' ∧ frame k' = frame k ∧ (k'.v.isSome → k.v.isSome)

/-- What a step comes to from two states that are the same for the thread. -/
structure Zone.Ok (r1 r2 : Res × St) (s1 s2 : St) : Prop where
  res : r1.1 = r2.1
  inr : O.InR r1.1
  alike : O.Alike r1.2 r2.2
  closed : O.Closed r1.2.mem
  old1 : O.Old r1.2.mem
  old2 : O.Old r2.2.mem
  kept1 : O.Kept s1.mem r1.2.mem
  kept2 : O.Kept s2.mem r2.2.mem
  effs : ∃ l, r1.2.effs = l ++ s1.effs ∧ r2.2.effs = l ++ s2.effs

variable {O}

theorem Zone.Kept.refl : O.Kept m m := ⟨fun _ _ _ => rfl, fun _ k h => ⟨k, h, rfl, id⟩⟩
theorem Zone.Kept.trans (a : O.Kept m m') (b : O.Kept m' m'') : O.Kept m m'' :=
  ⟨fun c π h => (b.hd c π h).trans (a.hd c π h), fun c k h => by
    obtain ⟨k1, h1, h2, h3⟩ := a.fr c k h
    obtain ⟨k2, h4, h5, h6⟩ := b.fr c k1 h1
    exact ⟨k2, h4, h5.trans h2, h3 ∘ h6⟩⟩
theorem Zone.Kept.old (a : O.Kept m m') (h : O.Old m) (l : m.length ≤ m'.length) : O.Old m' := by
  refine ⟨Nat.le_trans h.1 l, fun c k hc e v => ?_⟩
  obtain ⟨k0, h0⟩ : ∃ k0, m[c]? = some k0 := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hc h.1)⟩
  obtain ⟨k1, h1, h2, h3⟩ := a.fr c k0 h0
  rw [e] at h1; cases h1
  simp only [frame, Prod.mk.injEq] at h2
  rw [h2.1]; exact h.2 c k0 hc h0 (h3 v)
theorem Zone.Alike.len (h : O.Alike s1 s2) : s1.mem.length = s2.mem.length := by have := congrArg List.length h.sh; simpa using this
theorem Zone.Alike.closed (h : O.Alike s1 s2) (a : O.Closed s1.mem) : O.Closed s2.mem := fun c π p z e => a c π p z (by rw [h.at_ c π z]; exact e)

theorem Zone.In.at (h : O.In v) (e : v.at π = some u) : O.In u := fun ρ p c r a b => h (π ++ ρ) p c r (by rw [at_append, e]; exact a) b
theorem Zone.In.self (h : O.In p) (e : Cov p c ρ) : O.Z c ρ := h [] p c ρ (by simp [V.at]) e
theorem Zone.In.ptr (h : O.In (.ptr c p)) : O.Z c p := h.self ⟨rfl, List.prefix_rfl⟩
theorem In.mem {vs : List V} (h : ∀ (i : Nat) v, vs[i]? = some v → O.In v) : (∀ g, O.In (.data g vs)) ∧ O.In (.arr vs) := by
  refine ⟨fun g π p c ρ a b => ?_, fun π p c ρ a b => ?_⟩
  · cases π with
    | nil => simp [V.at] at a; subst a; exact b.elim
    | cons s π =>
      cases s <;> simp only [V.at, reduceCtorEq] at a
      split at a
      · rw [nth_eq, Option.bind_eq_some_iff] at a; obtain ⟨v, a1, a2⟩ := a; exact h _ v a1 π p c ρ a2 b
      · simp at a
  · cases π with
    | nil => simp [V.at] at a; subst a; exact b.elim
    | cons s π =>
      cases s <;> simp only [V.at, reduceCtorEq] at a
      rw [nth_eq, Option.bind_eq_some_iff] at a; obtain ⟨v, a1, a2⟩ := a; exact h _ v a1 π p c ρ a2 b
theorem In.part {i : Nat} {vs : List V} (h : O.In (.data g vs)) (e : vs[i]? = some v) : O.In v := h.at (π := [.part g i]) (by simp [V.at, nth_eq, e])
theorem In.elem {i : Nat} {vs : List V} (h : O.In (.arr vs)) (e : vs[i]? = some v) : O.In v := h.at (π := [.elem i]) (by simp [V.at, nth_eq, e])
theorem In.plain {v : V} (h : ∀ π p, v.at π = some p → p.isPtr = false) : O.In v := fun π p c ρ a b => by
  have := h π p a; cases p <;> simp [V.isPtr] at this <;> exact b.elim
theorem In.atom {v : V} (h : ∀ s π, v.at (s :: π) = none) (n : v.isPtr = false) : O.In v := In.plain fun π p a => by
  cases π with
  | nil => simp [V.at] at a; subst a; exact n
  | cons s π => rw [h] at a; simp at a
theorem In.sub {p : V} (e : ∀ s π, p.at (s :: π) = none) (h : ∀ c ρ, Cov p c ρ → O.Z c ρ) : O.In p := fun π q c ρ a b => by
  cases π with
  | nil => simp [V.at] at a; subst a; exact h c ρ b
  | cons s π => rw [e] at a; simp at a
theorem ptr_at (c p s π) : (V.ptr c p).at (s :: π) = none := by cases s <;> rfl
theorem cut_at (c o n s π) : (V.cut c o n).at (s :: π) = none := by cases s <;> rfl
theorem Zone.Closed.in (h : O.Closed m) (z : O.Z c π) (e : look m c π = some v) : O.In v := fun ρ p c' r a b =>
  h c (π ++ ρ) p (O.ext _ _ _ z) (by simp only [look, at_append] at e ⊢; rw [← Option.bind_assoc, e]; exact a) c' r b
theorem Zone.In.down (h : O.In (.ptr c p)) : O.In (.ptr c (p ++ q)) := In.sub (ptr_at _ _) fun c' ρ ⟨a, b⟩ => h.self ⟨a, (List.prefix_append _ _).trans b⟩

/-- Nothing is done to the memory. -/
theorem Zone.Ok.pure {s1 s2 : St} {r : Res} (a : O.Alike s1 s2) (c : O.Closed s1.mem) (o1 : O.Old s1.mem) (o2 : O.Old s2.mem) (h : O.InR r) : O.Ok (r, s1) (r, s2) s1 s2 :=
  ⟨rfl, h, a, c, o1, o2, .refl, .refl, [], rfl, rfl⟩

theorem look_set {m : Mem} (h : m[c]? = some k) : look (m.set c k') c' π = if c = c' then k'.v.bind (·.at π) else look m c' π := by
  simp only [look, List.getElem?_set]
  split
  · next e => subst e; have := (List.getElem?_eq_some_iff.1 h).1; simp [this]
  · rfl

theorem put_eq {s : St} : s.put c p x = (s.mem[c]?).bind fun k => (k.v.bind (·.put p x)).map fun w => { s with mem := s.mem.set c { k with v := some w } } := by
  simp only [St.put]; congr 1; funext k; cases k.v <;> rfl

/-- Write x at a place that can be reached. -/
theorem Zone.Ok.put {s1 s2 : St} (a : O.Alike s1 s2) (cl : O.Closed s1.mem) (o1 : O.Old s1.mem) (o2 : O.Old s2.mem) (z : O.Z c p) (hx : O.In x) :
    (s1.put c p x = none ∧ s2.put c p x = none) ∨ ∃ t1 t2, s1.put c p x = some t1 ∧ s2.put c p x = some t2 ∧ ∀ r, O.InR r → O.Ok (r, t1) (r, t2) s1 s2 := by
  have one : ∀ {s : St} {u}, look s.mem c p = some u → ∃ k v w, s.mem[c]? = some k ∧ k.v = some v ∧ v.put p x = some w ∧
      s.put c p x = some { s with mem := s.mem.set c { k with v := some w } } := by
    intro s u e
    simp only [look, Option.bind_eq_some_iff] at e
    obtain ⟨v, ⟨k, h1, h2⟩, h3⟩ := e
    obtain ⟨w, h4⟩ := put_some x (v := v) (p := p) (by rw [h3]; rfl)
    exact ⟨k, v, w, h1, h2, h4, by simp [put_eq, h1, h2, h4]⟩
  have zero : ∀ {s : St}, look s.mem c p = none → s.put c p x = none := by
    intro s e
    rw [put_eq]
    cases h1 : s.mem[c]? with
    | none => rfl
    | some k =>
      cases h2 : k.v with
      | none => simp [h2]
      | some v =>
        cases h3 : v.put p x with
        | none => simp [h2, h3]
        | some w => obtain ⟨u, h4⟩ := put_there h3; simp [look, h1, h2, h4] at e
  cases e1 : look s1.mem c p with
  | none => exact .inl ⟨zero e1, zero ((a.at_ c p z).symm.trans e1)⟩
  | some u =>
    have e2 := (a.at_ c p z).symm.trans e1
    obtain ⟨k1, v1, w1, h1, h2, h3, h4⟩ := one e1
    obtain ⟨k2, v2, w2, g1, g2, g3, g4⟩ := one e2
    refine .inr ⟨_, _, h4, g4, fun r hr => ?_⟩
    have kept : ∀ {s : St} {k v w}, s.mem[c]? = some k → k.v = some v → v.put p x = some w → O.Kept s.mem (s.mem.set c { k with v := some w }) := by
      intro s k v w h1 h2 h3
      constructor
      · intro c' π nz
        rw [look_set h1]
        split
        · next e =>
          subst e
          simp only [Option.bind_some, look, h1, h2]
          exact put_hd h3 fun ⟨q, e⟩ => nz (e ▸ O.ext _ _ q z)
        · rfl
      · intro c' k' h
        rw [List.getElem?_set]
        split
        · next e =>
          subst e; rw [h1] at h; cases h
          have := (List.getElem?_eq_some_iff.1 h1).1
          exact ⟨{ k with v := some w }, by simp [this], rfl, fun _ => by rw [h2]; rfl⟩
        · exact ⟨k', h, rfl, id⟩
    have K1 := kept h1 h2 h3
    have K2 := kept g1 g2 g3
    refine ⟨rfl, hr, ⟨?_, ?_, a.asked⟩, ?_, K1.old o1 (by simp), K2.old o2 (by simp), K1, K2, [], rfl, rfl⟩
    · intro c' π zz
      rw [look_set h1, look_set g1]
      split
      · next e =>
        subst e
        simp only [Option.bind_some]
        have same := a.at_ c π zz
        simp only [look, h1, h2, g1, g2, Option.bind_some] at same
        by_cases b1 : p <+: π
        · obtain ⟨q, rfl⟩ := b1; rw [(put_at h3).1, (put_at g3).1]
        · by_cases b2 : π <+: p
          · obtain ⟨q, rfl⟩ := b2; rw [put_in h3, put_in g3, same]
          · rw [put_apart h3 b1 b2, put_apart g3 b1 b2, same]
      · exact a.at_ c' π zz
    · have f1 := a.sh
      simp only [List.map_set, f1]
      congr 1
      have := congrArg (·[c]?) f1
      simp only [List.getElem?_map, h1, g1, Option.map_some, Option.some.injEq, frame, Prod.mk.injEq] at this ⊢
      exact this
    · intro c' π q zz e c'' ρ b
      rw [look_set h1] at e
      split at e
      · next e' =>
        subst e'
        simp only [Option.bind_some] at e
        by_cases b1 : p <+: π
        · obtain ⟨y, rfl⟩ := b1; rw [(put_at h3).1] at e; exact hx _ _ _ _ e b
        · have hq : q.isPtr = true := by cases q <;> first | rfl | exact b.elim
          have := ((put_at h3).2.1 π b1 q hq).1 e
          exact cl c π q zz (by simp [look, h1, h2, this]) _ _ b
      · exact cl c' π q zz e _ _ b

/-- Make a cell. -/
theorem Zone.Ok.new {s1 s2 : St} (a : O.Alike s1 s2) (cl : O.Closed s1.mem) (o1 : O.Old s1.mem) (o2 : O.Old s2.mem) (hx : O.In x) : O.Ok (s1.new r t x) (s2.new r t x) s1 s2 := by
  have lk : ∀ {m : Mem} {c π}, look (m ++ [⟨some x, r, t⟩]) c π = if c < m.length then look m c π else if c = m.length then x.at π else none := by
    intro m c π
    simp only [look, List.getElem?_append]
    split
    · rfl
    · split
      · next e => subst e; simp
      · next h1 h2 => rw [List.getElem?_eq_none (by simp; omega)]; rfl
  have kept : ∀ {m : Mem}, O.start ≤ m.length → O.Kept m (m ++ [⟨some x, r, t⟩]) := fun {m} hl => ⟨fun c π nz => by
    have : c < m.length := by have : ¬ O.start ≤ c := fun h => nz (O.own c π h); omega
    rw [lk, if_pos this], fun c k h => ⟨k, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h, rfl, id⟩⟩
  have l := a.len
  refine ⟨by simp [St.new, l], ?_, ⟨?_, by simp [St.new, a.sh], a.asked⟩, ?_, (kept o1.1).old o1 (by simp), (kept o2.1).old o2 (by simp), kept o1.1, kept o2.1, [], rfl, rfl⟩
  · exact In.sub (ptr_at _ _) fun c ρ ⟨e, _⟩ => O.own _ _ (e ▸ o1.1)
  · intro c π z
    simp only [St.new, lk, l]
    split
    · exact a.at_ c π z
    · rfl
  · intro c π p z e c' ρ b
    simp only [St.new, lk] at e
    split at e
    · exact cl c π p z e _ _ b
    · split at e
      · exact hx _ _ _ _ e b
      · simp at e

theorem look_free {s : St} : look (s.free c).mem c' π = if c = c' then none else look s.mem c' π := by
  simp only [look, St.free, List.getElem?_modify]
  split
  · next e => subst e; cases s.mem[c]? <;> simp
  · cases s.mem[c']? <;> simp

/-- Free a cell. -/
theorem Zone.Ok.free {s1 s2 : St} (a : O.Alike s1 s2) (cl : O.Closed s1.mem) (o1 : O.Old s1.mem) (o2 : O.Old s2.mem) (z : O.Z c []) (hr : O.InR r) :
    O.Ok (r, s1.free c) (r, s2.free c) s1 s2 := by
  have kept : ∀ {s : St}, O.Kept s.mem (s.free c).mem := fun {s} => ⟨fun c' π nz => by
      rw [look_free, if_neg]; rintro rfl; exact nz (O.ext _ [] π z), fun c' k h => by
      simp only [St.free, List.getElem?_modify, h, Option.map_some]
      split
      · exact ⟨_, rfl, rfl, by simp⟩
      · exact ⟨_, rfl, rfl, id⟩⟩
  refine ⟨rfl, hr, ⟨?_, ?_, a.asked⟩, ?_, kept.old o1 (by simp [St.free]), kept.old o2 (by simp [St.free]), kept, kept, [], rfl, rfl⟩
  · intro c' π zz; rw [look_free, look_free]; split
    · rfl
    · exact a.at_ c' π zz
  · have : ∀ s : St, (s.free c).mem.map frame = s.mem.map frame := by
      intro s; apply List.ext_getElem?; intro i
      simp only [St.free, List.getElem?_map, List.getElem?_modify]
      split <;> cases s.mem[i]? <;> rfl
    rw [this, this, a.sh]
  · intro c' π p zz e
    rw [look_free] at e
    split at e
    · simp at e
    · exact cl c' π p zz e

theorem look_leave {s : St} {k : Cell} (h : s.mem[c]? = some k) : look (s.leave d).mem c π = if k.home ≥ d then none else look s.mem c π := by
  simp only [look, St.leave, List.getElem?_map, h, Option.map_some, Option.bind_some]
  split <;> rfl

/-- Regions of the thread end. -/
theorem Zone.Ok.leave {dd : Nat} {s1 s2 : St} (a : O.Alike s1 s2) (cl : O.Closed s1.mem) (o1 : O.Old s1.mem) (o2 : O.Old s2.mem) (hd : O.d < dd) (hr : O.InR r) :
    O.Ok (r, s1.leave dd) (r, s2.leave dd) s1 s2 := by
  have none' : ∀ {s : St} {c π}, s.mem[c]? = none → look (s.leave dd).mem c π = none ∧ look s.mem c π = none := by
    intro s c π h; simp [look, St.leave, h]
  have kept : ∀ {s : St}, O.Old s.mem → O.Kept s.mem (s.leave dd).mem := fun {s} o => ⟨fun c π nz => by
      cases h : s.mem[c]? with
      | none => rw [(none' h).1, (none' h).2]
      | some k =>
        rw [look_leave h]
        split
        · next hk =>
          have hc : c < O.start := by have : ¬ O.start ≤ c := fun h => nz (O.own c π h); omega
          cases e : k.v with
          | none => simp [look, h, e]
          | some v => have := o.2 c k hc h (by rw [e]; rfl); omega
        · rfl, fun c k h => by
      simp only [St.leave, List.getElem?_map, h, Option.map_some]
      split
      · exact ⟨_, rfl, rfl, by simp⟩
      · exact ⟨_, rfl, rfl, id⟩⟩
  refine ⟨rfl, hr, ⟨?_, ?_, a.asked⟩, ?_, (kept o1).old o1 (by simp [St.leave]), (kept o2).old o2 (by simp [St.leave]), kept o1, kept o2, [], rfl, rfl⟩
  · intro c π z
    have f := congrArg (·[c]?) a.sh
    simp only [List.getElem?_map] at f
    cases h1 : s1.mem[c]? with
    | none =>
      cases h2 : s2.mem[c]? with
      | none => rw [(none' h1).1, (none' h2).1]
      | some => simp [h1, h2] at f
    | some k1 =>
      cases h2 : s2.mem[c]? with
      | none => simp [h1, h2] at f
      | some k2 =>
        simp only [h1, h2, Option.map_some, Option.some.injEq, frame, Prod.mk.injEq] at f
        rw [look_leave h1, look_leave h2, f.1, a.at_ c π z]
  · have : ∀ s : St, (s.leave dd).mem.map frame = s.mem.map frame := by
      intro s; simp only [St.leave, List.map_map]; apply List.map_congr_left; intro k _; simp only [Function.comp]; split <;> rfl
    rw [this, this, a.sh]
  · intro c π p z e
    cases h : s1.mem[c]? with
    | none => rw [(none' h).1] at e; simp at e
    | some k =>
      rw [look_leave h] at e
      split at e
      · simp at e
      · exact cl c π p z e

theorem Zone.Ok.trans {r1 r2 r1' r2' : Res × St} {s1 s2 : St} (a : O.Ok r1 r2 s1 s2) (b : O.Ok r1' r2' r1.2 r2.2) : O.Ok r1' r2' s1 s2 :=
  ⟨b.res, b.inr, b.alike, b.closed, b.old1, b.old2, a.kept1.trans b.kept1, a.kept2.trans b.kept2, by
    obtain ⟨l, h1, h2⟩ := a.effs; obtain ⟨k, h3, h4⟩ := b.effs
    exact ⟨k ++ l, by rw [h3, h1, List.append_assoc], by rw [h4, h2, List.append_assoc]⟩⟩

/-! ### The leaves -/

/-- What the world does with what it is given depends only on what that leads to, and changes only that; what it answers leads nowhere else. -/
def World.Local (W : World) : Prop := ∀ (O : Zone) n k vs t m1 m2, m1.map frame = m2.map frame → (∀ c π, O.Z c π → look m1 c π = look m2 c π) → O.Closed m1 →
  (∀ v ∈ vs, O.In v) → match W n k vs t m1, W n k vs t m2 with
    | none, none => True
    | some (v, l1), some (w, l2) => v = w ∧ O.In v ∧ l1.length = m1.length ∧ l2.length = m2.length ∧ (∀ c π, O.Z c π → look (left m1 l1) c π = look (left m2 l2) c π) ∧
      O.Closed (left m1 l1) ∧ O.Kept m1 (left m1 l1) ∧ O.Kept m2 (left m2 l2)
    | _, _ => False

theorem pick_in {ρ : List V} (hρ : ∀ (i : Nat) v, ρ[i]? = some v → O.In v) : ∀ {js vs}, pick ρ js = some vs → ∀ v ∈ vs, O.In v
  | [], vs, h => by simp [pick] at h; subst h; simp
  | j :: js, vs, h => by
    simp only [pick] at h
    split at h
    · next h1 h2 => simp at h; subst h; intro v hv; rcases List.mem_cons.1 hv with rfl | hv
                    · exact hρ _ _ h1
                    · exact pick_in hρ h2 v hv
    · simp at h

theorem span_same {s1 s2 : St} (a : O.Alike s1 s2) {v : V} (h : O.In v) : v.span s2 = v.span s1 := by
  cases v <;> try rfl
  next c p =>
  cases p with
  | nil => simp only [V.span, St.at_look, ← a.at_ c [] h.ptr]
  | cons => rfl
theorem span_in {s : St} {v : V} (h : O.In v) (e : v.span s = some (some (c, o, n))) : ∀ i, o ≤ i → i < o + n → ∀ ρ, O.Z c (.elem i :: ρ) := by
  intro i h1 h2 ρ
  cases v with
  | ptr c' p =>
    cases p with
    | cons => simp [V.span] at e
    | nil =>
      simp only [V.span] at e
      split at e <;> simp at e
      obtain ⟨rfl, _, _⟩ := e
      exact h.self ⟨rfl, List.nil_prefix⟩
  | cut => simp [V.span] at e; obtain ⟨rfl, rfl, rfl⟩ := e
           exact h.self ⟨rfl, i, h1, h2, by simp⟩
  | _ => simp [V.span] at e

theorem freeAll_local (D : Decls) : ∀ n l s1 s2, O.Alike s1 s2 → O.Closed s1.mem → O.Old s1.mem → O.Old s2.mem → (∀ x ∈ l, O.In x.2) →
    match freeAll D n l s1, freeAll D n l s2 with | none, none => True | some r1, some r2 => O.Ok r1 r2 s1 s2 | _, _ => False := by
  intro n
  induction n with
  | zero => intros; simp [freeAll]
  | succ n ih =>
    intro l s1 s2 a cl o1 o2 h
    cases l with
    | nil => simp only [freeAll]; exact .pure a cl o1 o2 (In.atom (by simp [V.at]) rfl)
    | cons x l =>
      obtain ⟨t, v⟩ := x
      have hv : O.In v := h (t, v) (by simp)
      have hl : ∀ x ∈ l, O.In x.2 := fun x hx => h x (by simp [hx])
      have rest : ∀ l', (∀ x ∈ l', O.In x.2) → match freeAll D n (l' ++ l) s1, freeAll D n (l' ++ l) s2 with | none, none => True | some r1, some r2 => O.Ok r1 r2 s1 s2 | _, _ => False :=
        fun l' h' => ih _ s1 s2 a cl o1 o2 fun x hx => (List.mem_append.1 hx).elim (h' x) (hl x)
      have same : ∀ r, O.InR r → O.Ok (r, s1) (r, s2) s1 s2 := fun r hr => .pure a cl o1 o2 hr
      cases t with
      | own t =>
        cases v with
        | ptr c p =>
          cases p with
          | cons => exact same .stuck trivial
          | nil =>
            simp only [freeAll, St.at_look, ← a.at_ c [] hv.ptr]
            cases e : look s1.mem c [] with
            | none => exact same .gone trivial
            | some w =>
              simp only
              have F := Zone.Ok.free a cl o1 o2 hv.ptr (r := .stop) trivial
              have := ih ((t, w) :: l) _ _ F.alike F.closed F.old1 F.old2 (fun x hx => by
                rcases List.mem_cons.1 hx with rfl | hx
                · exact cl.in hv.ptr e
                · exact hl x hx)
              revert this
              cases freeAll D n ((t, w) :: l) (s1.free c) <;> cases freeAll D n ((t, w) :: l) (s2.free c) <;> simp only [imp_self]
              exact fun G => F.trans G
        | _ => exact same .stuck trivial
      | arr t =>
        cases v with
        | arr vs => exact rest _ fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx; obtain ⟨i, hi⟩ := List.getElem?_of_mem hw; exact In.elem hv hi
        | _ => exact rest [] (by simp)
      | data k rs =>
        cases v with
        | data g vs =>
          simp only [freeAll]
          cases D.parts k rs g with
          | none => exact same .stuck trivial
          | some ts => exact rest _ (fun x hx => (List.getElem?_of_mem hx).elim fun i hi => In.part hv (List.getElem?_zip_eq_some.1 hi).2)
        | _ => exact rest [] (by simp)
      | _ => cases v <;> exact rest [] (by simp)

theorem leaf_local {P : Prog} {W : World} (hW : W.Local) {ρ : List V} (hρ : ∀ (i : Nat) v, ρ[i]? = some v → O.In v) (l : Leaf) {s1 s2 : St}
    (a : O.Alike s1 s2) (cl : O.Closed s1.mem) (o1 : O.Old s1.mem) (o2 : O.Old s2.mem) : O.Ok (leaf P W θ n ρ s1 l) (leaf P W θ n ρ s2 l) s1 s2 := by
  have same : ∀ {r}, O.InR r → O.Ok (r, s1) (r, s2) s1 s2 := fun hr => .pure a cl o1 o2 hr
  have int : ∀ {n}, O.InR (.ok (.int n)) := In.atom (fun s _ => by cases s <;> rfl) rfl
  have bit : ∀ {n}, O.InR (.ok (.bit n)) := In.atom (fun s _ => by cases s <;> rfl) rfl
  have unit : O.InR (.ok .unit) := In.atom (fun s _ => by cases s <;> rfl) rfl
  have list : ∀ {js vs}, pick ρ js = some vs → ∀ (i : Nat) v, vs[i]? = some v → O.In v := fun h i v e => pick_in hρ h v (List.mem_of_getElem? e)
  have look1 : ∀ {c p}, O.Z c p → s2.at c p = s1.at c p := fun z => (a.at_ _ _ z).symm
  cases l <;> simp only [leaf]
  case var i => split
                · next h => exact same (hρ _ _ h)
                · exact same trivial
  case weak i => split
                 · next h => exact same (hρ _ _ h)
                 · exact same trivial
  case fn => exact same (In.atom (fun s _ => by cases s <;> rfl) rfl)
  case prim k js t =>
    split
    · next vs h =>
      have := hW O s1.asked k vs t s1.mem s2.mem a.sh a.at_ cl (pick_in hρ h)
      rw [← a.asked]
      revert this
      cases W s1.asked k vs t s1.mem <;> cases W s1.asked k vs t s2.mem <;> simp only [false_implies]
      · exact fun _ => same trivial
      · next x y =>
        obtain ⟨v, l1⟩ := x; obtain ⟨w, l2⟩ := y
        rintro ⟨rfl, hv, e1, e2, h1, h2, h3, h4⟩
        have fr : ∀ {m : Mem} {l : List (Option V)}, l.length = m.length → (left m l).map frame = m.map frame := by
          intro m l e
          apply List.ext_getElem (by simp [e])
          intro i _ _; simp [frame]
        have F : O.Ok (.ok v, { s1 with mem := left s1.mem l1, asked := s1.asked + 1 }) (.ok v, { s2 with mem := left s2.mem l2, asked := s1.asked + 1 }) s1 s2 :=
          ⟨rfl, hv, ⟨h1, by simp only [fr e1, fr e2, a.sh], rfl⟩, h2, h3.old o1 (by simp [e1]), h4.old o2 (by simp [e2]), h3, h4, [], rfl, rfl⟩
        cases t.fresh with
        | none => exact F
        | some x => exact F.trans (.new F.alike F.closed F.old1 F.old2 hv)
    · exact same trivial
  case mk g js =>
    split
    · next h => exact same ((In.mem (list h)).1 _)
    · exact same trivial
  case new r t i => split
                    · next h => exact .new a cl o1 o2 (hρ _ _ h)
                    · exact same trivial
  case newArr r t i x =>
    split
    · next v h1 h2 =>
      refine .new a cl o1 o2 (In.mem fun i w e => ?_).2
      obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? e)
      cases x with
      | var j => exact hρ _ _ h2
      | tag => simp [Fill.val] at h2; subst h2; exact (In.mem (by simp)).1 _
    · exact same trivial
  case arrOf r t js =>
    split
    · next h => exact .new a cl o1 o2 (In.mem (list h)).2
    · exact same trivial
  case str bs =>
    refine .new a cl o1 o2 (In.mem fun i w e => ?_).2
    rw [List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨_, _, rfl⟩ := e; exact int
  case load i =>
    split
    · next c p h =>
      rw [look1 (hρ _ _ h).ptr]
      cases e : s1.at c p with
      | none => exact same trivial
      | some v => exact same (cl.in (hρ _ _ h).ptr e)
    · exact same trivial
  case store i j =>
    split
    · next c p v h1 h2 =>
      rcases Zone.Ok.put a cl o1 o2 (hρ _ _ h1).ptr (hρ _ _ h2) with ⟨e1, e2⟩ | ⟨t1, t2, e1, e2, h⟩
      · rw [e1, e2]; exact same trivial
      · rw [e1, e2]; exact h _ unit
    · exact same trivial
  case swap i j =>
    split
    · next c p v h1 h2 =>
      rw [look1 (hρ _ _ h1).ptr]
      cases e : s1.at c p with
      | none => exact same trivial
      | some w =>
        rcases Zone.Ok.put a cl o1 o2 (hρ _ _ h1).ptr (hρ _ _ h2) with ⟨e1, e2⟩ | ⟨t1, t2, e1, e2, h⟩
        · rw [e1, e2]; exact same trivial
        · rw [e1, e2]; exact h _ (cl.in (hρ _ _ h1).ptr e)
    · exact same trivial
  case field i f => split
                    · next h => exact same (hρ _ _ h).down
                    · exact same trivial
  case «at» i j =>
    split
    · next v x h1 h2 =>
      rw [span_same a (hρ _ _ h1)]
      cases e : v.span s1 with
      | none => exact same trivial
      | some y =>
        cases y with
        | none => exact same trivial
        | some y =>
          obtain ⟨c, o, n⟩ := y
          simp only
          split
          · refine same (In.sub (ptr_at _ _) fun c' ρ' ⟨e1, q, e2⟩ => ?_)
            subst e1; subst e2; exact span_in (hρ _ _ h1) e _ (by omega) (by omega) q
          · exact same trivial
    · exact same trivial
  case len i =>
    split
    · next v h1 =>
      rw [span_same a (hρ _ _ h1)]
      cases e : v.span s1 with
      | none => exact same trivial
      | some y =>
        cases y with
        | none => exact same trivial
        | some y =>
          simp only
          split
          · exact same int
          · exact same trivial
    · exact same trivial
  case slice i j k =>
    split
    · next v x m h1 h2 h3 =>
      rw [span_same a (hρ _ _ h1)]
      cases e : v.span s1 with
      | none => exact same trivial
      | some y =>
        cases y with
        | none => exact same trivial
        | some y =>
          obtain ⟨c, o, n⟩ := y
          simp only
          split
          · refine same (In.sub (cut_at _ _ _) fun c' ρ' ⟨e1, i, e2, e3, q, e4⟩ => ?_)
            subst e1; subst e4; exact span_in (hρ _ _ h1) e _ (by omega) (by omega) q
          · exact same trivial
    · exact same trivial
  case grow i j x =>
    split
    · next c n x' h1 h2 h3 =>
      rw [look1 (hρ _ _ h1).ptr]
      cases e : s1.at c [] with
      | none => exact same trivial
      | some w =>
        cases w <;> try exact same trivial
        next vs =>
        have hx : O.In x' := by
          cases x with
          | var j => exact hρ _ _ h3
          | tag => simp [Fill.val] at h3; subst h3; exact (In.mem (by simp)).1 _
        have hw : O.In (.arr (vs ++ List.replicate (n.toNat - vs.length) x')) := (In.mem fun i w e' => by
          rcases List.mem_append.1 (List.mem_of_getElem? e') with h | h
          · obtain ⟨k, hk⟩ := List.getElem?_of_mem h; exact In.elem (cl.in (hρ _ _ h1).ptr e) hk
          · rw [List.eq_of_mem_replicate h]; exact hx).2
        rcases Zone.Ok.put a cl o1 o2 (hρ _ _ h1).ptr hw with ⟨e1, e2⟩ | ⟨t1, t2, e1, e2, h⟩
        · simp only [e1, e2]; exact same trivial
        · simp only [e1, e2]; exact h _ unit
    · exact same trivial
    · exact same trivial
  case through i =>
    split
    · next c p h =>
      rw [look1 (hρ _ _ h).ptr]
      cases e : s1.at c p with
      | none => exact same trivial
      | some v => cases v <;> first | exact same (cl.in (hρ _ _ h).ptr e) | exact same trivial
    · exact same trivial
  case renew t i j x =>
    split
    · next c n x' h1 h2 h3 =>
      rw [look1 (hρ _ _ h1).ptr]
      cases e : s1.at c [] with
      | none => exact same trivial
      | some w =>
        cases w <;> try exact same trivial
        next vs =>
        have hx : O.In x' := by
          cases x with
          | var j => exact hρ _ _ h3
          | tag => simp [Fill.val] at h3; subst h3; exact (In.mem (by simp)).1 _
        have hw : O.In (.arr (vs ++ List.replicate (n.toNat - vs.length) x')) := (In.mem fun i w e' => by
          rcases List.mem_append.1 (List.mem_of_getElem? e') with h | h
          · obtain ⟨k, hk⟩ := List.getElem?_of_mem h; exact In.elem (cl.in (hρ _ _ h1).ptr e) hk
          · rw [List.eq_of_mem_replicate h]; exact hx).2
        have F := Zone.Ok.free a cl o1 o2 (hρ _ _ h1).ptr unit
        exact F.trans (.new F.alike F.closed F.old1 F.old2 hw)
    · exact same trivial
  case unbox i =>
    split
    · next c h =>
      rw [look1 (hρ _ _ h).ptr]
      cases e : s1.at c [] with
      | none => exact same trivial
      | some v => exact .free a cl o1 o2 (hρ _ _ h).ptr (cl.in (hρ _ _ h).ptr e)
    · exact same trivial
  case drop t i =>
    split
    · next v h =>
      have := freeAll_local P.D n [(t.sub θ, v)] s1 s2 a cl o1 o2 (by simp; exact hρ _ _ h)
      revert this
      cases freeAll P.D n [(t.sub θ, v)] s1 <;> cases freeAll P.D n [(t.sub θ, v)] s2 <;> simp only [false_implies]
      · exact fun _ => same trivial
      · exact id
    · exact same trivial
  all_goals (repeat' split) <;> first | exact same int | exact same bit | exact same unit | exact same trivial

/-! ### The whole thread -/

/-- What a thread does is the same from states that are the same for it, and it changes nothing that it does not reach. -/
def Tr.Local (O : Zone) (P : Prog) (W : World) : Tr → Prop
  | .done r => O.InR r
  | .step a k => ∀ s1 s2, O.Alike s1 s2 → O.Closed s1.mem → O.Old s1.mem → O.Old s2.mem →
      O.Ok (a.run P W s1) (a.run P W s2) s1 s2 ∧ (k (a.run P W s1).1).Local O P W

theorem Tr.Local.bind {P : Prog} {W : World} {f : Res → Tr} (hf : ∀ r, O.InR r → (f r).Local O P W) : ∀ {t : Tr}, t.Local O P W → (t.bind f).Local O P W
  | .done r, h => hf r h
  | .step a k, h => fun s1 s2 h1 h2 h3 h4 => ⟨(h s1 s2 h1 h2 h3 h4).1, Local.bind hf (h s1 s2 h1 h2 h3 h4).2⟩

/-- Two runs of a thread. -/
theorem Tr.Local.run {P : Prog} {W : World} : ∀ {t : Tr} {s1 s2 : St}, t.Local O P W → O.Alike s1 s2 → O.Closed s1.mem → O.Old s1.mem → O.Old s2.mem →
    O.Ok (t.run P W s1) (t.run P W s2) s1 s2
  | .done r, s1, s2, h, h1, h2, h3, h4 => .pure h1 h2 h3 h4 h
  | .step a k, s1, s2, h, h1, h2, h3, h4 => by
    obtain ⟨a1, a2⟩ := h s1 s2 h1 h2 h3 h4
    have := Tr.Local.run a2 a1.alike a1.closed a1.old1 a1.old2
    simp only [Tr.run]
    rw [← a1.res]
    exact a1.trans this

theorem Ok.look {P : Prog} {W : World} {a : Act} (h : ∀ s1 s2, O.Alike s1 s2 → O.Closed s1.mem → ∃ r, O.InR r ∧ a.run P W s1 = (r, s1) ∧ a.run P W s2 = (r, s2))
    {k : Res → Tr} (hk : ∀ r, O.InR r → (k r).Local O P W) : (Tr.step a k).Local O P W := by
  intro s1 s2 h1 h2 h3 h4
  obtain ⟨r, hr, e1, e2⟩ := h s1 s2 h1 h2
  rw [e1, e2]; exact ⟨.pure h1 h2 h3 h4 hr, hk r hr⟩

theorem effs_note (s : St) : s.note.effs = s.effs := by simp [St.effs, St.note]
theorem effs_catch (s : St) : s.catch.effs = s.effs := by simp [St.effs, St.catch]
theorem effs_notes (l : Leaf) (n : Nat) : St.effs ⟨[], 0, l.notes n⟩ = l.effs := by
  have : ∀ es : List String, (es.map Ev.eff).filterMap (fun | .eff e => some e | _ => none) = es := by intro es; induction es <;> simp_all
  simp only [St.effs, Leaf.notes, List.filterMap_append, this]; split <;> simp

/-! ### Which variables count -/

section
attribute [local instance] Fz.none

/-- May a variable marked so be used, or lent of? -/
def Mark.good (m : Mark) : Prop := m = .free ∨ ∃ κ, m = .lent κ false
/-- What the variables that can still be used lead to is the thread's. -/
def Avail (O : Zone) (Γ : Env) (ρ : List V) : Prop := ρ.length = Γ.length ∧ ∀ (i : Nat) t m v, Γ[i]? = some (t, m) → m.good → ρ[i]? = some v → O.In v
theorem Avail.le {Γ Γ' : Env} {ρ : List V} (a : Avail O Γ ρ) (h : Le Γ' Γ) : Avail O Γ' ρ := ⟨a.1.trans h.1.symm, fun i t m v e g r => by
  obtain ⟨m0, h1, h2⟩ := h.get e
  rcases h2 with rfl | rfl
  · exact a.2 i t _ v h1 g r
  · simp [Mark.good] at g⟩
theorem Avail.push {Γ : Env} {ρ vs : List V} {ts : List T} (a : Avail O Γ ρ) (l : vs.length = ts.length) (h : ∀ v ∈ vs, O.In v) : Avail O (fresh ts ++ Γ) (vs ++ ρ) := by
  refine ⟨by simp [fresh_len, l, a.1], fun i t m v e g r => ?_⟩
  by_cases hi : i < vs.length
  · rw [List.getElem?_append_left hi] at r; exact h v (List.mem_of_getElem? r)
  · rw [List.getElem?_append_right (by omega)] at r
    rw [List.getElem?_append_right (by rw [fresh_len]; omega), fresh_len, ← l] at e
    exact a.2 _ t m v e g r
theorem use_good {D : Decls} {keep : Nat} {Γ Γ' : Env} (h : use D keep Γ i = some (t, Γ')) : ∃ t, Γ[i]? = some (t, .free) := by
  unfold use at h
  split at h
  · next t' e => exact ⟨t', e⟩
  · simp at h
theorem uses_good {D : Decls} {keep : Nat} : ∀ {js : List Nat} {Γ Γ' : Env} {ts : List T}, uses D keep Γ js = some (ts, Γ') → ts.length = js.length ∧ ∀ j ∈ js, ∃ t, Γ[j]? = some (t, .free)
  | [], Γ, Γ', ts, h => by simp [uses] at h; simp [← h.1]
  | j :: js, Γ, Γ', ts, h => by
    simp only [uses] at h
    split at h
    · next t Γ1 h1 =>
      split at h
      · next us Γ2 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨l, h3⟩ := uses_good h2
        refine ⟨by simp [l], fun k hk => ?_⟩
        rcases List.mem_cons.1 hk with rfl | hk
        · exact use_good h1
        · obtain ⟨t', h4⟩ := h3 k hk
          obtain ⟨m, h5, h6⟩ := (use_same h1).le.get h4
          rcases h6 with rfl | h6
          · exact ⟨t', h5⟩
          · simp at h6
      · simp at h
    · simp at h
theorem Avail.free {i : Nat} {Γ : Env} {ρ : List V} (a : Avail O Γ ρ) (h : ∃ t, Γ[i]? = some (t, .free)) (e : ρ[i]? = some v) : O.In v := by
  obtain ⟨t, h⟩ := h; exact a.2 i t _ v h (.inl rfl) e
theorem pick_sub {ρ : List V} : ∀ {js vs}, (∀ j ∈ js, ∀ v, ρ[j]? = some v → O.In v) → pick ρ js = some vs → vs.length = js.length ∧ ∀ v ∈ vs, O.In v
  | [], vs, _, h => by simp [pick] at h; subst h; simp
  | j :: js, vs, hρ, h => by
    simp only [pick] at h
    split at h
    · next v us h1 h2 =>
      simp at h; subst h
      obtain ⟨a, b⟩ := pick_sub (fun k hk => hρ k (by simp [hk])) h2
      refine ⟨by simp [a], fun w hw => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hρ j (by simp) _ h1
      · exact b w hw
    · simp at h
theorem Avail.uses {Γ Γ' : Env} {ρ : List V} {D : Decls} {keep : Nat} (a : Avail O Γ ρ) (h : uses D keep Γ js = some (ts, Γ')) (e : pick ρ js = some vs) : vs.length = ts.length ∧ ∀ v ∈ vs, O.In v := by
  obtain ⟨l, g⟩ := uses_good h
  obtain ⟨m, b⟩ := pick_sub (fun j hj v hv => a.free (g j hj) hv) e
  exact ⟨m.trans l.symm, b⟩

def Fill.vars : Fill → List Nat | .var j => [j] | .tag .. => []
def Leaf.vars : Leaf → List Nat
  | .var i | .cast _ _ _ _ _ i | .b2n _ _ i | .weak _ _ i | .new _ _ _ i | .load i | .field i _ | .len i | .through i | .unbox i | .drop _ i => [i]
  | .lit .. | .bit _ | .unit | .fn .. | .str _ => []
  | .ar _ _ _ i j | .cmp _ _ _ i j | .eqb _ i j | .store i j | .swap i j | .at i j => [i, j]
  | .prim _ js _ | .mk _ _ _ js | .arrOf _ _ js => js
  | .newArr _ _ _ i x => i :: x.vars
  | .slice i j k => [i, j, k] | .grow i j x | .renew _ i j x => i :: j :: x.vars

theorem pick_same {ρ ρ' : List V} : ∀ {js : List Nat}, (∀ j ∈ js, ρ'[j]? = ρ[j]?) → pick ρ' js = pick ρ js
  | [], _ => rfl
  | j :: js, h => by simp only [pick, h j (by simp), pick_same fun k hk => h k (List.mem_cons_of_mem _ hk)]
theorem Fill.val_same {ρ ρ' : List V} {x : Fill} (h : ∀ j ∈ x.vars, ρ'[j]? = ρ[j]?) : x.val ρ' = x.val ρ := by
  cases x with
  | var j => exact h j (by simp [Fill.vars])
  | tag => rfl
/-- Only its variables count for a leaf. -/
theorem leaf_same {P : Prog} {W : World} {ρ ρ' : List V} (l : Leaf) (h : ∀ i ∈ l.vars, ρ'[i]? = ρ[i]?) (s : St) : leaf P W θ n ρ' s l = leaf P W θ n ρ s l := by
  cases l <;> simp only [Leaf.vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h <;> simp only [leaf]
  case prim => rw [pick_same h]
  case mk => rw [pick_same h]
  case arrOf => rw [pick_same h]
  case newArr => rw [h.1, Fill.val_same h.2]
  case grow => rw [h.1, h.2.1, Fill.val_same h.2.2]
  case renew => rw [h.1, h.2.1, Fill.val_same h.2.2]
  case slice => rw [h.1, h.2.1, h.2.2]
  all_goals first | rw [h.1, h.2] | rw [h]
theorem Fill.good {D : Decls} {x : At} {Γ Γ' : Env} {y : Fill} (a : Le Γ' Γ) (h : y.ty D x Γ' = some t) : ∀ i ∈ y.vars, ∃ t, Γ[i]? = some (t, .free) := by
  cases y with
  | tag => simp [Fill.vars]
  | var j =>
    simp only [Fill.vars, List.mem_singleton, forall_eq]
    simp only [Fill.ty] at h
    split at h
    · next u e => obtain ⟨m, h1, h2⟩ := a.get e; rcases h2 with rfl | h2
                  · exact ⟨_, h1⟩
                  · simp at h2
    · simp at h
/-- What the checker lets through uses only what can be used. -/
theorem leaf_good {P : Prog} {x : At} {keep : Nat} {Γ Γ' : Env} {l : Leaf} (h : inferLeaf P x keep Γ l = some (t, Γ')) : ∀ i ∈ l.vars, ∃ t, Γ[i]? = some (t, .free) := by
  cases l <;> simp only [inferLeaf] at h <;> simp only [Leaf.vars]
  case newArr =>
    split at h
    · next e =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨⟨u, Γ1⟩, h1, w, h2, _⟩ := e
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact use_good h1
      · exact Fill.good (use_same h1).le h2 i hi
    · simp at h
  case grow =>
    split at h
    · next e =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨⟨u, Γ1⟩, h1, w, h2, _⟩ := e
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact (uses_good h1).2 _ (by simp)
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact (uses_good h1).2 _ (by simp)
        · exact Fill.good (uses_same h1).le h2 i hi
    · simp at h
  case renew =>
    split at h
    · next e =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨⟨u, Γ1⟩, h1, w, h2, _⟩ := e
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact (uses_good h1).2 _ (by simp)
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact (uses_good h1).2 _ (by simp)
        · exact Fill.good (uses_same h1).le h2 i hi
    · simp at h
  all_goals first
    | simp only [List.not_mem_nil, false_implies, implies_true]
    | (simp only [List.mem_singleton, forall_eq]; exact use_good h)
    | (split at h
       all_goals first
         | (next e => exact (uses_good e).2)
         | (next e => simp only [List.mem_singleton, forall_eq]; exact use_good e)
         | (next e _ => exact (uses_good e).2)
         | (next _ e => exact (uses_good e).2)
         | (simp at h; done))
theorem leaf_local' {P : Prog} {W : World} (hW : W.Local) {ρ : List V} (l : Leaf) (hρ : ∀ i ∈ l.vars, ∀ v, ρ[i]? = some v → O.In v) {s1 s2 : St}
    (a : O.Alike s1 s2) (cl : O.Closed s1.mem) (o1 : O.Old s1.mem) (o2 : O.Old s2.mem) : O.Ok (leaf P W θ n ρ s1 l) (leaf P W θ n ρ s2 l) s1 s2 := by
  -- (the others may as well be units)
  have get : ∀ i, (ρ.mapIdx fun i v => if i ∈ l.vars then v else .unit)[i]? = (ρ[i]?).map fun v => if i ∈ l.vars then v else .unit := fun i => by simp
  have same : ∀ i ∈ l.vars, (ρ.mapIdx fun i v => if i ∈ l.vars then v else .unit)[i]? = ρ[i]? := fun i hi => by rw [get]; simp [hi]
  rw [← leaf_same l same s1, ← leaf_same l same s2]
  refine leaf_local hW (fun i v h => ?_) l a cl o1 o2
  rw [get, Option.map_eq_some_iff] at h
  obtain ⟨w, h1, rfl⟩ := h
  split
  · next hi => exact hρ i hi w h1
  · exact In.atom (fun s _ => by cases s <;> rfl) rfl
theorem lend_good (h : lend n u t m = some (t', m')) : m.good := by
  cases m with
  | free => exact .inl rfl
  | moved => unfold lend at h; split at h <;> simp at h
  | lent κ w => cases w with
    | false => exact .inr ⟨κ, rfl⟩
    | true => unfold lend at h; split at h <;> simp at h
theorem Avail.seen {Γ : Env} {ρ : List V} (a : Avail O Γ ρ) (D : Decls) (n : Nat) (js zs : List Nat) : Avail O (seen D n js zs Γ) ρ := by
  refine ⟨a.1.trans seen_len.symm, fun i t m v e g r => ?_⟩
  have hi : i < Γ.length := by have := (List.getElem?_eq_some_iff.1 e).1; rwa [seen_len] at this
  obtain ⟨⟨t0, m0⟩, h0⟩ : ∃ x, Γ[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
  cases hh : held D js zs i t0 with
  | false => rw [seen_own h0 hh] at e; cases e; exact a.2 i _ _ v h0 g r
  | true =>
    rcases seen_held (n := n) h0 hh with ⟨t', h1⟩ | ⟨_, _, _, _, _, _, h2, _⟩
    · rw [h1] at e; cases e; simp [Mark.good] at g
    · exact a.2 i _ _ v h0 h2 r
theorem arm_some {D : Decls} {arms : Arms} (h : D.arm k arms g n = some o) (hk : D.datas[k]? = some vs0) : ∃ us, vs0.toList[g]? = some us ∧ n = us.length ∧ arms.get g = some o := by
  unfold Decls.arm at h
  split at h
  · next e =>
    simp only [hk, Option.bind_some, Option.map_eq_some_iff] at e
    obtain ⟨us, e1, e2⟩ := e
    exact ⟨us, by simpa using e1, e2.symm, h⟩
  · simp at h

theorem evalT_local {P : Prog} {W : World} (hP : P.check = true) (hW : W.Local) : ∀ n,
    (∀ x d θ ρ e keep Γ L R F t Γ', O.d ≤ d → infer P x keep Γ L R F e = some (t, Γ') → keep ≤ Γ.length → Avail O Γ ρ → (evalT P n d θ ρ e).Local O P W) ∧
    (∀ x d θ ρ vs b Γ ts R F t Γ', O.d ≤ d → infer P x Γ.length (fresh ts ++ Γ) (some ts) R F b = some (t, Γ') → vs.length = ts.length → Avail O Γ ρ → (∀ v ∈ vs, O.In v) → (roundsT P n d θ ρ vs b).Local O P W) ∧
    (∀ d f rs vs, O.d ≤ d → (∀ v ∈ vs, O.In v) → (runT P n d f rs vs).Local O P W) := by
  have note : ∀ {t : Tr}, t.Local O P W → (Tr.step .note fun _ => t).Local O P W := fun h s1 s2 h1 h2 h3 h4 =>
    ⟨⟨rfl, In.atom (fun s _ => by cases s <;> rfl) rfl, ⟨h1.at_, h1.sh, h1.asked⟩, h2, h3, h4, .refl, .refl, [], effs_note _, effs_note _⟩, h⟩
  have caught : ∀ {t : Tr}, t.Local O P W → (Tr.step .catch fun _ => t).Local O P W := fun h s1 s2 h1 h2 h3 h4 =>
    ⟨⟨rfl, In.atom (fun s _ => by cases s <;> rfl) rfl, ⟨h1.at_, h1.sh, h1.asked⟩, h2, h3, h4, .refl, .refl, [], effs_catch _, effs_catch _⟩, h⟩
  have leave : ∀ {d r} {k : Res → Tr}, O.d < d → O.InR r → (k r).Local O P W → (Tr.step (.leave d r) k).Local O P W := fun hd hr hk s1 s2 h1 h2 h3 h4 =>
    ⟨.leave h1 h2 h3 h4 hd hr, hk⟩
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by rw [evalT]; trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by rw [roundsT]; trivial, fun _ _ _ _ _ _ => by rw [runT]; trivial⟩
  | succ n ih =>
    obtain ⟨ev, ro, ru⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro x d θ ρ e keep Γ L R F t Γ' hd h hk A
      have out : ∀ {x θ ρ e keep Γ L R F t Γ'}, infer P x keep Γ L R F e = some (t, Γ') → keep ≤ Γ.length → Avail O Γ ρ →
          ((evalT P n (d + 1) θ ρ e).bind fun r => .step (.leave (d + 1) r) .done).Local O P W :=
        fun h hk a => .bind (fun r hr => leave (k := .done) (by omega) hr hr) (ev _ _ _ _ _ _ _ _ _ _ _ _ (by omega) h hk a)
      have one : ∀ {Γ : Env} {ρ : List V} {t v}, Avail O Γ ρ → O.In v → Avail O ((t, .free) :: Γ) (v :: ρ) := fun {_ _ t v} a hv => a.push (ts := [t]) (vs := [v]) rfl (by simpa using hv)
      cases e with
      | leaf l =>
        rw [infer] at h
        split at h
        · have g := leaf_good h
          rw [evalT]; refine note fun s1 s2 h1 h2 h3 h4 => ?_
          have h1' : O.Alike { s1 with did := l.notes s1.mem.length ++ s1.did } { s2 with did := l.notes s2.mem.length ++ s2.did } :=
            ⟨h1.at_, h1.sh, h1.asked⟩
          have := leaf_local' (P := P) (θ := θ) (n := n) hW l (fun i hi v hv => A.free (g i hi) hv) h1' h2 h3 h4
          exact ⟨⟨this.res, this.inr, this.alike, this.closed, this.old1, this.old2, this.kept1, this.kept2, by
            obtain ⟨k, e1, e2⟩ := this.effs
            refine ⟨k ++ l.effs, ?_, ?_⟩
            · simp only [Act.run]; rw [e1, ← effs_notes l s1.mem.length]; simp only [St.effs, List.filterMap_append, List.append_assoc]
            · simp only [Act.run]; rw [e2, ← effs_notes l s2.mem.length]; simp only [St.effs, List.filterMap_append, List.append_assoc]⟩, this.inr⟩
        · simp at h
      | bind a b =>
        rw [infer] at h
        split at h
        · next t1 Γ1 h1 =>
          split at h
          · next h2 =>
            have s1 := infer_same a h1 hk
            rw [evalT]; refine note (.bind (fun r hr => ?_) (ev _ _ _ _ _ _ _ _ _ _ _ _ hd h1 hk A))
            cases r <;> first | exact hr | exact ev _ _ _ _ _ _ _ _ _ _ _ _ hd h2 (by simp [s1.1]; omega) (one (A.le s1.le) hr)
          · simp at h
        · simp at h
      | ite i a b =>
        rw [infer] at h
        split at h
        · split at h
          · next h1 h2 => rw [evalT]; refine note ?_; split <;> first | exact ev _ _ _ _ _ _ _ _ _ _ _ _ hd h1 hk A | exact ev _ _ _ _ _ _ _ _ _ _ _ _ hd h2 hk A | trivial
          · simp at h
        · simp at h
      | loop js b =>
        rw [infer] at h
        split at h
        · next h1 =>
          split at h
          · split at h
            · next h2 =>
              rw [evalT]; refine note ?_; split
              · next e => obtain ⟨l, i⟩ := A.uses h1 e; exact ro _ _ _ _ _ _ _ _ _ _ _ _ hd h2 l (A.le (uses_same h1).le) i
              · trivial
            · simp at h
          · simp at h
        · simp at h
      | recur js _ =>
        unfold infer at h
        split at h
        · next h1 => rw [evalT]; refine note ?_; split
                     · next e => exact (A.uses h1 e).2
                     · trivial
        · simp at h
      | call f rs js =>
        rw [infer] at h
        split at h
        · next h1 => rw [evalT]; refine note ?_; split
                     · next e => exact ru _ _ _ _ hd (A.uses h1 e).2
                     · trivial
        · simp at h
      | callv i rs js =>
        rw [infer] at h
        split at h
        · next h1 => rw [evalT]; refine note ?_; split
                     · next e => exact ru _ _ _ _ hd (A.uses h1 e).2
                     · trivial
        · simp at h
      | sw u kk i arms e t0 =>
        rw [infer] at h
        split at h
        · next k rs Γ1 h1 =>
          split at h
          · simp at h
          · next hr =>
            simp at hr; obtain ⟨rfl, rfl⟩ := hr
            split at h
            · next vs0 hk0 =>
              split at h
              · next h2 =>
                have s1 := use_same h1
                have k' := s1.1 ▸ hk
                have B := (inferArms_same arms h2 k' (fun u Δ hd => infer_same e hd k')).2
                rw [evalT]; refine note ?_
                split
                · next g vs hv =>
                  split
                  · next b hb =>
                    obtain ⟨us, b1, b2, b3⟩ := arm_some hb hk0
                    obtain ⟨o, c1, c2⟩ := B g us b1
                    rw [b3] at c1; cases c1
                    obtain ⟨Δ, c2, _⟩ := c2
                    refine ev _ _ _ _ _ _ _ _ _ _ _ _ hd c2 (by simp; omega) ((A.le s1.le).push (by simp [b2]) fun v hv' => ?_)
                    obtain ⟨j, hj⟩ := List.getElem?_of_mem hv'; exact In.part (A.free (use_good h1) hv) hj
                  · next hb =>
                    obtain ⟨us, b1, b2, b3⟩ := arm_some hb hk0
                    obtain ⟨o, c1, c2⟩ := B g us b1
                    rw [b3] at c1; cases c1
                    obtain ⟨Δ, c2, _⟩ := c2
                    exact ev _ _ _ _ _ _ _ _ _ _ _ _ hd c2 k' (A.le s1.le)
                  · trivial
                · trivial
              · simp at h
            · simp at h
        · next k rs Γ1 h1 =>
          split at h
          · next hr =>
            simp at hr; obtain ⟨rfl, rfl⟩ := hr
            split at h
            · next vs0 hk0 =>
              split at h
              · next h2 =>
                have s1 := use_same h1
                have k' := s1.1 ▸ hk
                have B := (inferArms_same arms h2 k' (fun u Δ hd => infer_same e hd k')).2
                rw [evalT]; refine note ?_
                split
                · next c p hv =>
                  have hp := A.free (use_good h1) hv
                  refine Ok.look (fun s1 s2 h1 h2 => ?_) fun r hr => ?_
                  · simp only [Act.run, St.at_look, ← h1.at_ c p hp.ptr]
                    cases e : look s1.mem c p with
                    | none => exact ⟨.gone, trivial, rfl, rfl⟩
                    | some v => exact ⟨.ok v, h2.in hp.ptr e, rfl, rfl⟩
                  · split
                    · next g vs =>
                      split
                      · next b hb =>
                        obtain ⟨us, b1, b2, b3⟩ := arm_some hb hk0
                        obtain ⟨o, c1, c2⟩ := B g us b1
                        rw [b3] at c1; cases c1
                        obtain ⟨Δ, c2, _⟩ := c2
                        refine ev _ _ _ _ _ _ _ _ _ _ _ _ hd c2 (by simp; omega) ((A.le s1.le).push (by simp [b2]) fun v hv' => ?_)
                        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hv'; exact hp.down
                      · next hb =>
                        obtain ⟨us, b1, b2, b3⟩ := arm_some hb hk0
                        obtain ⟨o, c1, c2⟩ := B g us b1
                        rw [b3] at c1; cases c1
                        obtain ⟨Δ, c2, _⟩ := c2
                        exact ev _ _ _ _ _ _ _ _ _ _ _ _ hd c2 k' (A.le s1.le)
                      · trivial
                    · trivial
                    · exact hr
                · trivial
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      | raise i t _ =>
        rw [infer] at h
        split at h
        · next h1 => rw [evalT]; refine note ?_; split
                     · next e => exact A.free (use_good h1) e
                     · trivial
        · simp at h
      | «try» t e h' =>
        rw [infer] at h
        split at h
        · next h1 =>
          split at h
          · next h2 =>
            rw [evalT]; refine note (.bind (fun r hr => ?_) (ev _ _ _ _ _ _ _ _ _ _ _ _ hd h1 (Nat.le_refl _) A))
            cases r <;> first | exact hr | (simp only; split; exact caught (ev _ _ _ _ _ _ _ _ _ _ _ _ hd h2 (by simp; omega) (one A hr)); exact hr)
          · simp at h
        · simp at h
      | halt _ => rw [evalT]; exact note trivial
      | region b =>
        rw [infer] at h
        split at h
        · split at h
          · next h1 => rw [evalT]; exact note (out h1 hk A)
          · simp at h
        · simp at h
      | borrow u i b =>
        rw [infer] at h
        split at h
        · split at h
          · next t1 m1 h0 =>
            split at h
            · next h1 =>
              split at h
              · next h2 =>
                rw [evalT]; refine note ?_; split
                · next v hv =>
                  have hi := A.2 i _ _ v h0 (lend_good h1) hv
                  refine out h2 (by simp; omega) (one ⟨by simp [A.1], fun j t m w e g r => ?_⟩ hi)
                  by_cases hj : i = j
                  · subst hj; rw [hv] at r; cases r; exact hi
                  · rw [List.getElem?_set_ne hj] at e; exact A.2 j t m w e g r
                · trivial
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      | split i j b =>
        rw [infer] at h
        split at h
        · next h0 =>
          split at h
          · next h1 =>
            have s1 := uses_same h0
            rw [evalT]; refine note ?_
            split
            · next v x hv _ =>
              have hi := A.free ((uses_good h0).2 i (by simp)) hv
              refine Ok.look (fun s1 s2 h1 h2 => ?_) fun r hr => ?_
              · simp only [Act.run, span_same h1 hi]
                cases e : v.span s1 with
                | none => exact ⟨.stuck, trivial, rfl, rfl⟩
                | some y => cases y with
                  | none => exact ⟨.gone, trivial, rfl, rfl⟩
                  | some y =>
                    obtain ⟨c, o, m⟩ := y
                    refine ⟨.ok (.cut c o m), In.sub (cut_at _ _ _) fun c' ρ' ⟨e1, i, e2, e3, q, e4⟩ => ?_, rfl, rfl⟩
                    subst e1; subst e4; exact span_in hi e _ e2 e3 q
              · split
                · next c o m =>
                  split
                  · next hm =>
                    refine ev _ _ _ _ _ _ _ _ _ _ _ _ hd h1 (by simp [s1.1]; omega) ((A.le s1.le).push rfl fun v hv => ?_)
                    have hr : O.In (.cut c o m) := hr
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl
                    · exact In.sub (cut_at _ _ _) fun c' ρ' ⟨e1, i, e2, e3, e4⟩ => hr.self ⟨e1, i, e2, by omega, e4⟩
                    · exact In.sub (cut_at _ _ _) fun c' ρ' ⟨e1, i, e2, e3, e4⟩ => hr.self ⟨e1, i, by omega, by omega, e4⟩
                  · trivial
                · exact hr
            · trivial
          · simp at h
        · simp at h
      | par js ks zs a b =>
        rw [infer] at h
        split at h
        · split at h
          · next Δ h1 =>
            split at h
            · next h2 =>
              have hk1 : keep ≤ (seen P.D x.n ks zs Γ).length := by rw [seen_len]; exact hk
              have l1 := (infer_same a h1 hk1).after
              rw [evalT]; refine note (.bind (fun r hr => leave (by omega) hr ?_) (ev _ _ _ _ _ _ _ _ _ _ _ _ (by omega) h1 hk1 (A.seen _ _ _ _)))
              cases r <;> first | exact out h2 (by rw [seen_len, l1.1]; exact hk) ((A.le l1.le).seen _ _ _ _) | exact hr
            · simp at h
          · simp at h
        · simp at h
    · intro x d θ ρ vs b Γ ts R F t Γ' hd h l A hv
      rw [roundsT]
      refine .bind (fun r hr => ?_) (ev _ _ _ _ _ _ _ _ _ _ _ _ hd h (by simp) (A.push l hv))
      cases r with
      | again us =>
        simp only
        split
        · next e => exact ro _ _ _ _ _ _ _ _ _ _ _ _ hd h (e.trans l) A hr
        · trivial
      | _ => exact hr
    · intro d f rs vs hd hv
      rw [runT]
      split
      · next g hg =>
        split
        · next l =>
          have c := hP
          simp only [Prog.check, Bool.and_eq_true] at c
          have c := c.2
          rw [Array.all_eq_true_iff_forall_mem] at c
          have c := c g (Array.mem_of_getElem? hg)
          simp only [Bool.and_eq_true] at c
          have c := c.2
          split at c
          · next t Γ1 h4 =>
            have A : Avail O (fresh g.sig.ps) vs := by
              have := (show Avail O [] [] from ⟨rfl, fun i t m v e => by simp at e⟩).push l hv
              simpa using this
            refine .bind (fun r hr => ?_) (ev _ _ _ _ _ _ _ _ _ _ _ _ hd h4 (Nat.zero_le _) A)
            cases r <;> first | exact hr | trivial
          · simp at c
        · trivial
      · trivial
end
end Ki.Own
