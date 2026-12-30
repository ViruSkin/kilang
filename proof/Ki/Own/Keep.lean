import Ki.Own.Sound
import Ki.Own.Once
/-!
# Nothing that must be freed is forgotten: the theorem

A cell made for an owner (`new none`, not that of a variable) is at every step either freed or has an owner that can still be used: from the variables a way leads
to it through pointers that own (`Keeps`). `checked_kept`: so when a function that `Kept.check` accepts is done, what it made on the heap is freed, or belongs to its result.
After an error was caught this is said of the cells made since: what was alive when it was raised, the code that `kic` writes there frees.

What could go wrong is a knot: a cell put into itself through a reference is owned by nothing that can be used. `Inv` says that this cannot be (`Inv.no_knot`):
while the reference is good, all that owns the cell is lent.
-/
namespace Ki.Own
set_option linter.unusedSectionVars false

/-! ### Ways through owners -/

/-- In v, seen as a t, is the owner of cell a. -/
def Holds (D : Decls) (t : T) (v : V) (a : Nat) : Prop := ∃ π u, t.way D π = some (.own u) ∧ v.at π = some (.ptr a [])
/-- There can be an owner in a t. -/
def T.owns (D : Decls) (t : T) : Prop := ∃ π u, t.way D π = some (.own u)

inductive Path (E : Nat → Nat → Prop) : Nat → Nat → Prop
  | refl : Path E a a
  | step : E a b → Path E b c → Path E a c

theorem Path.mono {E E' : Nat → Nat → Prop} (h : ∀ a b, E a b → E' a b) (p : Path E a b) : Path E' a b := by
  induction p with
  | refl => exact .refl
  | step e _ ih => exact .step (h _ _ e) ih
theorem Path.trans {E : Nat → Nat → Prop} (p : Path E a b) (q : Path E b c) : Path E a c := by
  induction p with
  | refl => exact q
  | step e _ ih => exact .step e (ih q)
/-- The way after the last time it left x, and that to x. -/
theorem Path.cut {E : Nat → Nat → Prop} (x : Nat) (p : Path E a c) : Path (fun a b => a ≠ x ∧ E a b) a c ∨
    (Path (fun a b => a ≠ x ∧ E a b) a x ∧ ∃ b, E x b ∧ Path (fun a b => a ≠ x ∧ E a b) b c) := by
  induction p with
  | refl => exact .inl .refl
  | @step a b c e _ ih =>
    by_cases h : a = x
    · subst h
      rcases ih with i | ⟨_, b', i, j⟩
      · exact .inr ⟨.refl, b, e, i⟩
      · exact .inr ⟨.refl, b', i, j⟩
    · rcases ih with i | ⟨j, i⟩
      · exact .inl (.step ⟨h, e⟩ i)
      · exact .inr ⟨.step ⟨h, e⟩ j, i⟩

/-- Cell a owns cell b. -/
def Edge (D : Decls) (m : Mem) (a b : Nat) : Prop := ∃ k w, m[a]? = some k ∧ k.v = some w ∧ Holds D k.ty w b

/-- How many cells there were when an error was caught last. -/
def old : List Ev → Nat | [] => 0 | .caught n :: _ => n | _ :: r => old r

theorem old_app {es did : List Ev} (h : ∀ e ∈ es, ∀ n, e ≠ .caught n) : old (es ++ did) = old did := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have := ih fun e' h' => h e' (by simp [h'])
    cases e with
    | caught n => exact absurd rfl (h (.caught n) (by simp) n)
    | _ => simpa [old] using this

/-- Must this cell have an owner? -/
def Live (D : Decls) (s : St) (c : Nat) : Prop := ∃ k, s.mem[c]? = some k ∧ k.v.isSome ∧ old s.did ≤ c ∧ (.own c ∈ s.did ∨ k.ty.owns D)
/-- Cells that owners are to free, or that hold owners, are of the heap. -/
structure Heap (D : Decls) (s : St) : Prop where
  own : ∀ c, .own c ∈ s.did → ∃ k, s.mem[c]? = some k ∧ k.home = 0
  ty : ∀ (c : Nat) k, s.mem[c]? = some k → k.ty.owns D → k.home = 0
/-- S: the values that can be used, with their types. -/
abbrev Pool := T → V → Prop
def From (D : Decls) (s : St) (S : Pool) (a : Nat) : Prop := a < old s.did ∨ ∃ t v, S t v ∧ Holds D t v a
structure Keeps (D : Decls) (S : Pool) (s : St) : Prop where
  heap : Heap D s
  held : ∀ c, Live D s c → ∃ a, From D s S a ∧ Path (Edge D s.mem) a c

variable {D : Decls} {S S' : Pool} {s : St} {P : Prog} {m : Mem} {G : Gh} {d : Nat} {κ : Type} {R : κ → Option Sl} {θ : List Nat}

theorem Holds.owns (h : Holds D t v a) : t.owns D := by obtain ⟨π, u, h, _⟩ := h; exact ⟨π, u, h⟩

theorem Keeps.mono (h : Keeps D S s) (g : ∀ t v a, S t v → Holds D t v a → ∃ t' v', S' t' v' ∧ Holds D t' v' a) : Keeps D S' s :=
  ⟨h.heap, fun c l => by
    obtain ⟨a, f, p⟩ := h.held c l
    exact ⟨a, f.imp id fun ⟨t, v, x, y⟩ => g t v a x y, p⟩⟩
theorem Keeps.sub (h : Keeps D S s) (g : ∀ t v, S t v → t.owns D → S' t v) : Keeps D S' s := h.mono fun t v _ a b => ⟨t, v, g t v a b.owns, b⟩

/-- Something was taken down that is no news of cells. -/
theorem Heap.did {es : List Ev} (h : Heap D s) (n : ∀ e ∈ es, (∀ n, e ≠ .caught n) ∧ ∀ n, e ≠ .own n) : Heap D { s with did := es ++ s.did } :=
  ⟨fun c a => h.own c (by
    rcases List.mem_append.1 a with a | a
    · exact absurd rfl ((n _ a).2 c)
    · exact a), h.ty⟩
theorem Keeps.did {es : List Ev} (h : Keeps D S s) (n : ∀ e ∈ es, (∀ n, e ≠ .caught n) ∧ ∀ n, e ≠ .own n) : Keeps D S { s with did := es ++ s.did } := by
  have o : old (es ++ s.did) = old s.did := old_app fun e a => (n e a).1
  refine ⟨h.heap.did n, fun c l => ?_⟩
  obtain ⟨k, a, b, e, f⟩ := l
  simp only [o] at e
  obtain ⟨a, f, p⟩ := h.held c ⟨k, a, b, e, f.imp (fun f => by
    rcases List.mem_append.1 f with f | f
    · exact absurd rfl ((n _ f).2 c)
    · exact f) id⟩
  exact ⟨a, by simpa only [From, o] using f, p⟩
theorem Keeps.note (h : Keeps D S s) : Keeps D S s.note := h.did (es := [.was s.mem]) (by simp)
theorem Heap.note (h : Heap D s) : Heap D s.note := h.did (es := [.was s.mem]) (by simp)
/-- When an error is caught nothing is asked of what was there. -/
theorem Heap.catch (h : Heap D s) : Keeps D S s.catch := by
  refine ⟨⟨fun c a => h.own c (by simpa [St.catch] using a), h.ty⟩, fun c l => ?_⟩
  obtain ⟨k, a, _, e, _⟩ := l
  have := (List.getElem?_eq_some_iff.1 a).1
  simp only [St.catch, old] at e this; omega

/-! ### Types that own nothing -/

theorem way_sub_eq {D : Decls} {θ : List Nat} : ∀ {p : List Step} {t : T}, (t.sub θ).way D p = (t.way D p).map (T.sub θ)
  | [], t => by simp [T.way]
  | s :: p, t => by
    cases t <;> cases s <;> simp only [T.way, T.sub, Option.map_none]
    · exact way_sub_eq
    · rw [parts_sub]
      next k rs g i =>
      cases D.parts k rs g with
      | none => rfl
      | some ts =>
        simp only [Option.map_some, Option.bind_some, List.getElem?_map]
        cases ts[i]? with
        | none => rfl
        | some t => exact way_sub_eq
theorem owns_sub {t : T} : (t.sub θ).owns D ↔ t.owns D := by
  constructor
  · rintro ⟨π, u, h⟩
    rw [way_sub_eq, Option.map_eq_some_iff] at h
    obtain ⟨u', h, e⟩ := h
    cases u' <;> simp [T.sub] at e
    exact ⟨π, _, h⟩
  · rintro ⟨π, u, h⟩; exact ⟨π, _, way_sub h⟩
theorem holds_sub {t : T} : Holds D (t.sub θ) v a ↔ Holds D t v a := by
  constructor
  · rintro ⟨π, u, h, e⟩
    rw [way_sub_eq, Option.map_eq_some_iff] at h
    obtain ⟨u', h, e'⟩ := h
    cases u' <;> simp [T.sub] at e'
    exact ⟨π, _, h, e⟩
  · rintro ⟨π, u, h, e⟩; exact ⟨π, _, way_sub h, e⟩
theorem atom_owns {t : T} (h : t.atom = true) : ¬ t.owns D := by
  rintro ⟨π, u, e⟩
  cases t <;> simp [T.atom] at h <;> cases π <;> simp [T.way] at e
theorem copy_owns (hD : D.Fine) {t : T} (h : t.copy D = true) : ¬ t.owns D := by
  rintro ⟨π, u, e⟩; have := way_copy hD e h; simp [T.copy] at this
theorem arr_owns {t : T} (h : (T.arr t).owns D) : t.owns D := by
  obtain ⟨π, u, e⟩ := h
  cases π with
  | nil => simp [T.way] at e
  | cons s π => cases s <;> simp [T.way] at e; exact ⟨π, u, e⟩

theorem lin_way {K : Kept} (hf : K.fine = true) : ∀ {p : List Step} {t u : T}, t.lin K.holds = false → t.way K.P.D p = some u → u.lin K.holds = false
  | [], t, u, h, e => by simp [T.way] at e; subst e; exact h
  | s :: p, t, u, h, e => by
    cases t <;> cases s <;> simp only [T.way] at e <;> try (simp at e; done)
    · exact lin_way hf (by simpa [T.lin] using h) e
    · next k rs g i =>
      split at e
      · next t' h1 =>
        obtain ⟨ts, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
        simp only [Decls.parts, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h2
        obtain ⟨us, ⟨vs, a, b⟩, rfl⟩ := h2
        simp only [List.getElem?_map, Option.map_eq_some_iff] at h3
        obtain ⟨w, c, rfl⟩ := h3
        have hk : k < K.P.D.datas.size := (Array.getElem?_eq_some_iff.1 a).1
        simp only [Kept.fine, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hf
        rcases hf k hk with f | f
        · simp only [T.lin] at h; rw [h] at f; simp at f
        · have e1 : K.P.D.datas.getD k #[] = vs := by simp [Array.getD_eq_getD_getElem?, a]
          rw [e1, Array.all_eq_true_iff_forall_mem] at f
          have := List.all_eq_true.1 (f us (Array.mem_of_getElem? b)) w (List.mem_of_getElem? c)
          refine lin_way (K := K) ?_ (t := w.sub rs) ?_ e
          · simp only [Kept.fine, List.all_eq_true, List.mem_range, Bool.or_eq_true]; exact hf
          · have ls : ∀ w : T, (w.sub rs).lin K.holds = w.lin K.holds := by
              intro w; induction w with
              | arr t ih => simpa [T.sub, T.lin] using ih
              | _ => rfl
            rw [ls]; simpa using this
      · simp at e
theorem lin_owns {K : Kept} (hf : K.fine = true) {t : T} (h : t.lin K.holds = false) : ¬ t.owns K.P.D := by
  rintro ⟨π, u, e⟩; have := lin_way hf h e; simp [T.lin] at this
theorem heed_owns {K : Kept} (hf : K.fine = true) {t : T} (h : t.owns K.P.D) : K.heed t = some t := by
  unfold Kept.heed; cases e : t.lin K.holds with
  | true => rfl
  | false => exact absurd h (lin_owns hf e)

/-! ### No knot -/

theorem Inv.no_knot [Fz] {x : V} {t t1 : T} {xs : List (T × V)} (I : Inv P d (Fr ((.ref true r t, .ptr c p) :: (t1, x) :: xs) R) m G)
    (h : Holds P.D t1 x a) (q : Path (Edge P.D m) a c) : False := by
  have o0 : Occ P (Fr ((.ref true r t, .ptr c p) :: (t1, x) :: xs) R) m G (.var (.inl 0) []) (.ptr c p) (.ref true r t) none :=
    I.at_occ (i := 0) rfl rfl (by simp [V.at]) rfl
  have key : ∀ {a c'}, Path (Edge P.D m) a c' → c = c' → ∀ l u k, Occ P (Fr ((.ref true r t, .ptr c p) :: (t1, x) :: xs) R) m G l (.ptr a []) (.own u) k → ∃ κ w, k = some (κ, w) := by
    intro a c' q
    induction q with
    | refl =>
      rintro rfl l u k o
      have n : (Loc.var (.inl 0) [] : Loc (Nat ⊕ κ)) ≠ l := by rintro rfl; have := (o0.same o).2.1; simp at this
      rcases I.al _ _ _ _ _ _ _ _ o0 o n rfl ⟨c, p, ⟨rfl, List.prefix_refl _⟩, ⟨rfl, List.nil_prefix⟩⟩ with ⟨_, _, e, _⟩ | ⟨_, κ, w, e, _⟩
      · simp at e
      · exact ⟨κ, w, e⟩
    | step e _ ih =>
      intro hc l u k o
      obtain ⟨k0, w, e1, e2, π, u', e3, e4⟩ := e
      obtain ⟨c1, e5, lv, e6, _⟩ := (o.has I).owned
      cases e5
      obtain ⟨v, e7, _⟩ := I.cel _ lv
      rw [e1] at e7; cases e7; cases e2
      have o1 := Occ.cell (S := Fr ((.ref true r t, .ptr c p) :: (t1, x) :: xs) R) lv e3 (show look m _ π = some (.ptr _ []) by simp [look, e1, e4]; rfl) rfl
      obtain ⟨κ1, w1, e8⟩ := ih hc _ _ _ o1
      rcases I.cov _ _ _ _ _ _ _ _ e8 lv o ⟨rfl, List.nil_prefix⟩ with ⟨_, κ', u', e9, _⟩ | ⟨e9, _⟩
      · exact ⟨κ', u', e9⟩
      · simp [T.uq, T.pt] at e9
  obtain ⟨π, u, h1, h2⟩ := h
  obtain ⟨_, _, e⟩ := key q rfl _ _ _ (I.at_occ (i := 1) rfl h1 h2 rfl)
  simp at e

/-! ### What is done to memory -/

/-- What is in cell c is written over at p, where x comes to stand. -/
theorem Keeps.write {w0 w1 x o : V} {h0 : Nat} {ty t : T} (J : Keeps D S s) (hm : s.mem[c]? = some ⟨some w0, h0, ty⟩) (put : w0.put p x = some w1) (at0 : w0.at p = some o)
    (way : ty.way D p = some t) (h1 : ∀ t' v' a, S t' v' → Holds D t' v' a → (∃ t2 v2, S' t2 v2 ∧ Holds D t2 v2 a) ∨ Holds D t x a)
    (h2 : ∀ a, Holds D t o a → ∃ t2 v2, S' t2 v2 ∧ Holds D t2 v2 a) (no : ∀ a, Holds D t x a → ¬ Path (Edge D s.mem) a c) :
    Keeps D S' { s with mem := s.mem.set c ⟨some w1, h0, ty⟩ } := by
  have hc := (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨p1, p2, _⟩ := put_at put
  have same : ∀ {c'}, c' ≠ c → (s.mem.set c ⟨some w1, h0, ty⟩)[c']? = s.mem[c']? := fun n => List.getElem?_set_ne (Ne.symm n)
  have self : (s.mem.set c ⟨some w1, h0, ty⟩)[c]? = some ⟨some w1, h0, ty⟩ := List.getElem?_set_self hc
  have edge : ∀ a b, (a ≠ c ∧ Edge D s.mem a b) → Edge D (s.mem.set c ⟨some w1, h0, ty⟩) a b := by
    rintro a b ⟨n, k, w, e⟩; exact ⟨k, w, by rw [same n]; exact e.1, e.2⟩
  -- (what x owns the cell owns now)
  have new : ∀ {a}, Holds D t x a → Edge D (s.mem.set c ⟨some w1, h0, ty⟩) c a := by
    rintro a ⟨π, u, e1, e2⟩
    exact ⟨_, _, self, rfl, p ++ π, u, by rw [way_append _ way]; exact e1, by rw [p1]; exact e2⟩
  have src : ∀ {a}, From D s S a → From D { s with mem := s.mem.set c ⟨some w1, h0, ty⟩ } S' a ∨ Holds D t x a := by
    rintro a (h | ⟨t', v', a1, a2⟩)
    · exact .inl (.inl h)
    · exact (h1 t' v' a a1 a2).imp .inr id
  have weak : ∀ {a b}, Path (fun a b => a ≠ c ∧ Edge D s.mem a b) a b → Path (Edge D s.mem) a b := fun q => q.mono fun _ _ h => h.2
  -- the cell has an owner that is not in it
  have root : ty.owns D → ∃ a, From D { s with mem := s.mem.set c ⟨some w1, h0, ty⟩ } S' a ∧ Path (Edge D (s.mem.set c ⟨some w1, h0, ty⟩)) a c := by
    intro ho
    by_cases hl : old s.did ≤ c
    · obtain ⟨a, f, q⟩ := J.held c ⟨_, hm, rfl, hl, .inr ho⟩
      have q : Path (fun a b => a ≠ c ∧ Edge D s.mem a b) a c := (q.cut c).elim id (·.1)
      rcases src f with f | f
      · exact ⟨a, f, q.mono edge⟩
      · exact absurd (weak q) (no a f)
    · exact ⟨c, .inl (by simpa using hl), .refl⟩
  refine ⟨⟨fun c' h => ?_, fun c' k h ho => ?_⟩, fun c' l => ?_⟩
  · obtain ⟨k, a, b⟩ := J.heap.own c' h
    by_cases n : c' = c
    · subst n; rw [hm] at a; cases a; exact ⟨_, self, b⟩
    · exact ⟨k, by rw [same n]; exact a, b⟩
  · by_cases n : c' = c
    · subst n; rw [self] at h; cases h; have := J.heap.ty _ _ hm ho; exact this
    · rw [same n] at h; exact J.heap.ty _ _ h ho
  · have l0 : Live D s c' := by
      obtain ⟨k, a, b, e⟩ := l
      by_cases n : c' = c
      · subst n; rw [self] at a; cases a; exact ⟨_, hm, rfl, e⟩
      · rw [same n] at a; exact ⟨k, a, b, e⟩
    obtain ⟨a, f, q⟩ := J.held c' l0
    rcases q.cut c with q | ⟨_, b, ⟨k, w, e1, e2, π, u, e3, e4⟩, q⟩
    · rcases src f with f | f
      · exact ⟨a, f, q.mono edge⟩
      · obtain ⟨a', f', q'⟩ := root (by obtain ⟨π, u, h⟩ := f.owns; exact ⟨p ++ π, u, by rw [way_append _ way]; exact h⟩)
        exact ⟨a', f', q'.trans (.step (new f) (q.mono edge))⟩
    · rw [hm] at e1; cases e1; cases e2
      by_cases hp : p <+: π
      · obtain ⟨π, rfl⟩ := hp
        rw [way_append _ way] at e3
        rw [at_append, at0] at e4
        exact ⟨b, .inr (h2 b ⟨π, u, e3, e4⟩), q.mono edge⟩
      · obtain ⟨a', f', q'⟩ := root ⟨π, u, e3⟩
        exact ⟨a', f', q'.trans (.step ⟨_, _, self, rfl, π, u, e3, (p2 π hp _ rfl).2 e4⟩ (q.mono edge))⟩

/-- Cell c is freed; what was in it can be used. -/
theorem Keeps.free {w0 : V} {h0 : Nat} {ty : T} (J : Keeps D S s) (hm : s.mem[c]? = some ⟨some w0, h0, ty⟩)
    (h1 : ∀ t' v' a, S t' v' → Holds D t' v' a → (∃ t2 v2, S' t2 v2 ∧ Holds D t2 v2 a) ∨ a = c)
    (h2 : ∀ a, Holds D ty w0 a → ∃ t2 v2, S' t2 v2 ∧ Holds D t2 v2 a) : Keeps D S' (s.free c) := by
  have same : ∀ {c'}, c' ≠ c → (s.free c).mem[c']? = s.mem[c']? := fun n => let _ : Fz := .none; free_ne n
  have self : (s.free c).mem[c]? = some ⟨none, h0, ty⟩ := by simp [St.free, hm]
  have edge : ∀ a b, (a ≠ c ∧ Edge D s.mem a b) → Edge D (s.free c).mem a b := by
    rintro a b ⟨n, k, w, e⟩; exact ⟨k, w, by rw [same n]; exact e.1, e.2⟩
  have stay : ∀ {c'}, Path (fun a b => a ≠ c ∧ Edge D s.mem a b) c c' → c' = c := by
    intro c' q; cases q with
    | refl => rfl
    | step e _ => exact absurd rfl e.1
  refine ⟨⟨fun c' h => ?_, fun c' k h ho => ?_⟩, fun c' l => ?_⟩
  · obtain ⟨k, a, b⟩ := J.heap.own c' h
    by_cases n : c' = c
    · subst n; rw [hm] at a; cases a; exact ⟨_, self, b⟩
    · exact ⟨k, by rw [same n]; exact a, b⟩
  · by_cases n : c' = c
    · subst n; rw [self] at h; cases h; have := J.heap.ty _ _ hm ho; exact this
    · rw [same n] at h; exact J.heap.ty _ _ h ho
  · obtain ⟨k, a, b, e⟩ := l
    have n : c' ≠ c := by rintro rfl; rw [self] at a; cases a; simp at b
    rw [same n] at a
    obtain ⟨a, f, q⟩ := J.held c' ⟨k, a, b, e⟩
    rcases q.cut c with q | ⟨_, b, ⟨k, w, e1, e2, e3⟩, q⟩
    · rcases f with f | ⟨t', v', f1, f2⟩
      · exact ⟨a, .inl f, q.mono edge⟩
      · rcases h1 t' v' a f1 f2 with f | rfl
        · exact ⟨a, .inr f, q.mono edge⟩
        · exact absurd (stay q) n
    · rw [hm] at e1; cases e1; cases e2
      exact ⟨b, .inr (h2 b e3), q.mono edge⟩

/-- A new cell; es: what is taken down of it. -/
theorem Keeps.new {w : V} {ty : T} {es : List Ev} {q : Nat} (J : Keeps D S s) (hes : ∀ e ∈ es, (∀ n, e ≠ .caught n) ∧ ∀ n, e = .own n → n = s.mem.length ∧ r = 0) (hr : ty.owns D → r = 0)
    (h1 : ∀ t' v' a, S t' v' → Holds D t' v' a → (∃ t2 v2, S' t2 v2 ∧ Holds D t2 v2 a) ∨ Holds D ty w a)
    (h2 : .own s.mem.length ∈ es ∨ ty.owns D → ∃ t2 v2, S' t2 v2 ∧ Holds D t2 v2 s.mem.length) :
    Keeps D S' ⟨s.mem ++ [⟨some w, r, ty⟩], q, es ++ s.did⟩ := by
  have o : old (es ++ s.did) = old s.did := old_app fun e a => (hes e a).1
  have self : (s.mem ++ [⟨some w, r, ty⟩])[s.mem.length]? = some ⟨some w, r, ty⟩ := by simp
  have got : ∀ {c : Nat} {k}, s.mem[c]? = some k → (s.mem ++ [⟨some w, r, ty⟩])[c]? = some k := fun h => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  have back : ∀ {c : Nat} {k}, (s.mem ++ [⟨some w, r, ty⟩])[c]? = some k → s.mem[c]? = some k ∨ (c = s.mem.length ∧ k = ⟨some w, r, ty⟩) := by
    intro c k h
    by_cases hc : c < s.mem.length
    · rw [List.getElem?_append_left hc] at h; exact .inl h
    · rw [List.getElem?_append_right (by omega)] at h
      cases hx : c - s.mem.length <;> rw [hx] at h <;> simp at h
      exact .inr ⟨by omega, h.symm⟩
  have edge : ∀ a b, Edge D s.mem a b → Edge D (s.mem ++ [⟨some w, r, ty⟩]) a b := fun a b ⟨k, w, e⟩ => ⟨k, w, got e.1, e.2⟩
  refine ⟨⟨fun c h => ?_, fun c k h ho => ?_⟩, fun c l => ?_⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := (hes _ h).2 c rfl; exact ⟨_, self, rfl⟩
    · obtain ⟨k, a, b⟩ := J.heap.own c h; exact ⟨k, got a, b⟩
  · rcases back h with h | ⟨_, rfl⟩
    · exact J.heap.ty _ _ h ho
    · exact hr ho
  · obtain ⟨k, a, b, e, f⟩ := l
    simp only [o] at e
    rcases back a with a | ⟨rfl, rfl⟩
    · have hc := (List.getElem?_eq_some_iff.1 a).1
      obtain ⟨a, g, q⟩ := J.held c ⟨k, a, b, e, f.imp (fun f => by
        rcases List.mem_append.1 f with f | f
        · have := ((hes _ f).2 c rfl).1; omega
        · exact f) id⟩
      rcases g with g | ⟨t', v', g1, g2⟩
      · exact ⟨a, .inl (by simpa only [o] using g), q.mono edge⟩
      · rcases h1 t' v' a g1 g2 with g | g
        · exact ⟨a, .inr g, q.mono edge⟩
        · exact ⟨_, .inr (h2 (.inr g.owns)), .step ⟨_, _, self, rfl, g⟩ (q.mono edge)⟩
    · refine ⟨_, .inr (h2 (f.imp (fun f => ?_) id)), .refl⟩
      rcases List.mem_append.1 f with f | f
      · exact f
      · obtain ⟨k, a, _⟩ := J.heap.own _ f
        have := (List.getElem?_eq_some_iff.1 a).1; omega

/-- What cell c owns, it owns after. -/
theorem Keeps.more {w0 w1 : V} {h0 : Nat} {ty : T} (J : Keeps D S s) (hm : s.mem[c]? = some ⟨some w0, h0, ty⟩) (h : ∀ a, Holds D ty w0 a → Holds D ty w1 a) :
    Keeps D S { s with mem := s.mem.set c ⟨some w1, h0, ty⟩ } := by
  have hc := (List.getElem?_eq_some_iff.1 hm).1
  have same : ∀ {c'}, c' ≠ c → (s.mem.set c ⟨some w1, h0, ty⟩)[c']? = s.mem[c']? := fun n => List.getElem?_set_ne (Ne.symm n)
  have self : (s.mem.set c ⟨some w1, h0, ty⟩)[c]? = some ⟨some w1, h0, ty⟩ := List.getElem?_set_self hc
  refine ⟨⟨fun c' h => ?_, fun c' k h ho => ?_⟩, fun c' l => ?_⟩
  · obtain ⟨k, a, b⟩ := J.heap.own c' h
    by_cases n : c' = c
    · subst n; rw [hm] at a; cases a; exact ⟨_, self, b⟩
    · exact ⟨k, by rw [same n]; exact a, b⟩
  · by_cases n : c' = c
    · subst n; rw [self] at h; cases h; have := J.heap.ty _ _ hm ho; exact this
    · rw [same n] at h; exact J.heap.ty _ _ h ho
  · obtain ⟨k, a, b, e⟩ := l
    obtain ⟨a, f, q⟩ := J.held c' (by
      by_cases n : c' = c
      · subst n; rw [self] at a; cases a; exact ⟨_, hm, rfl, e⟩
      · rw [same n] at a; exact ⟨k, a, b, e⟩)
    refine ⟨a, f, q.mono ?_⟩
    rintro a b ⟨k, w, e1, e2, e3⟩
    by_cases n : a = c
    · subst n; rw [hm] at e1; cases e1; cases e2; exact ⟨_, _, self, rfl, h b e3⟩
    · exact ⟨k, w, by rw [same n]; exact e1, e2, e3⟩

/-- Regions end. -/
theorem Heap.leave (h : Heap D s) (hd : 0 < d) : Heap D (s.leave d) := by
  refine ⟨fun c a => ?_, fun c k a ho => ?_⟩
  · obtain ⟨k, a, b⟩ := h.own c a
    exact ⟨k, by simp only [St.leave, List.getElem?_map, a, Option.map_some, b]; rw [ite_eq_right (by omega)], b⟩
  · simp only [St.leave, List.getElem?_map, Option.map_eq_some_iff] at a
    obtain ⟨k0, a, rfl⟩ := a
    have := h.ty c k0 a (by split at ho <;> exact ho)
    split <;> exact this
theorem Keeps.leave (J : Keeps D S s) (hd : 0 < d) : Keeps D S (s.leave d) := by
  refine ⟨J.heap.leave hd, fun c l => ?_⟩
  obtain ⟨k, a, b, e, f⟩ := l
  simp only [St.leave, List.getElem?_map, Option.map_eq_some_iff] at a
  obtain ⟨k0, a, rfl⟩ := a
  have : k0.v.isSome := by split at b <;> first | (simp at b; done) | exact b
  obtain ⟨a, g, q⟩ := J.held c ⟨k0, a, this, e, f.imp id fun f => by split at f <;> exact f⟩
  refine ⟨a, g, q.mono ?_⟩
  rintro a b ⟨k, w, e1, e2, e3⟩
  exact ⟨k, w, by simp only [St.leave, List.getElem?_map, e1, Option.map_some, J.heap.ty _ _ e1 e3.owns]; rw [ite_eq_right (by omega)], e2, e3⟩

/-- The world answers. -/
theorem Keeps.world {vs : List (Option V)} {q : Nat} (J : Keeps P.D S s) (hl : vs.length = s.mem.length) (h : ∀ (c : Nat) k v, s.mem[c]? = some k → vs[c]? = some v → Tame P k v) :
    Keeps P.D S ⟨left s.mem vs, q, s.did⟩ := by
  have back : ∀ {c : Nat} {k}, (left s.mem vs)[c]? = some k → ∃ k0, s.mem[c]? = some k0 ∧ k.ty = k0.ty ∧ k.home = k0.home ∧ (k.v.isSome → k0.v.isSome) := by
    intro c k e
    simp only [left, List.getElem?_zipWith] at e
    split at e <;> simp at e
    next k0 v a b =>
      subst e
      refine ⟨k0, a, rfl, rfl, fun e => ?_⟩
      have := h c k0 v a b
      cases x : k0.v <;> cases v <;> simp_all [Tame]
  have forth : ∀ {c : Nat} {k0}, s.mem[c]? = some k0 → ∃ v, (left s.mem vs)[c]? = some { k0 with v } ∧ Tame P k0 v := by
    intro c k0 a
    have hc : c < vs.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 a).1
    exact ⟨vs[c], by simp only [left, List.getElem?_zipWith, a, List.getElem?_eq_getElem hc], h c k0 _ a (List.getElem?_eq_getElem hc)⟩
  refine ⟨⟨fun c a => ?_, fun c k a ho => ?_⟩, fun c l => ?_⟩
  · obtain ⟨k, a, b⟩ := J.heap.own c a
    obtain ⟨v, a, _⟩ := forth a; exact ⟨_, a, b⟩
  · obtain ⟨k0, b, e1, e2, _⟩ := back a
    rw [e2]; exact J.heap.ty c k0 b (e1 ▸ ho)
  · obtain ⟨k, a, b, e, f⟩ := l
    obtain ⟨k0, a, e1, _, e3⟩ := back a
    obtain ⟨a, g, q⟩ := J.held c ⟨k0, a, e3 b, e, f.imp id fun f => e1 ▸ f⟩
    refine ⟨a, g, q.mono ?_⟩
    rintro a b ⟨k, w, x1, x2, π, u, x3, x4⟩
    obtain ⟨v, y1, y2⟩ := forth x1
    simp only [Tame, x2] at y2
    cases v with
    | none => exact y2.elim
    | some v => exact ⟨_, v, y1, rfl, π, u, x3, (y2.2.1 π _ rfl).2 x4⟩
end Ki.Own
