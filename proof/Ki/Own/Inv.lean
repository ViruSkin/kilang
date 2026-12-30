import Ki.Own.Core
/-!
# What holds of the memory at every step

Every pointer, be it in a variable or in a cell, is an arrow to a place. `Inv` says of all arrows together:
- they lead to what their types say, and that is there (`ty`, `cel`, `here`);
- of two arrows to overlapping places, one of them unique, one is lent: until a region ends that the other does not outlive, and it covers the other (`al`);
- an arrow that lies in a place, and is lent, can be reached only through arrows that are lent for as long (`cov`).
-/
namespace Ki.Own
set_option linter.unusedSectionVars false
variable {P : Prog}

/-! ### Regions -/

@[simp] theorem rg_zero : rg θ 0 = 0 := rfl
theorem rg_rg (θ rs : List Nat) (r : Nat) : rg θ (rg rs r) = rg (rs.map (rg θ)) r := by
  cases r with
  | zero => rfl
  | succ r => simp only [rg, List.getD_eq_getElem?_getD, List.getElem?_map]; cases rs[r]? <;> simp [rg]

theorem T.sub_sub (θ rs : List Nat) (t : T) : (t.sub rs).sub θ = t.sub (rs.map (rg θ)) := by
  induction t with
  | ref u r t ih => simp [T.sub, rg_rg, ih]
  | arr t ih | own t ih => simp [T.sub, ih]
  | data k rs' => simp [T.sub, rg_rg]
  | _ => rfl

theorem rg_le {θ : List Nat} (h : ∀ r ∈ θ, r ≤ d) (r : Nat) : rg θ r ≤ d := by
  cases r with
  | zero => simp
  | succ r =>
    simp only [rg, List.getD_eq_getElem?_getD]
    cases e : θ[r]? with
    | none => simp
    | some x => exact h x (List.mem_of_getElem? e)

theorem T.sub_upto {θ : List Nat} (h : ∀ r ∈ θ, r ≤ d) (t : T) : (t.sub θ).upto d = true := by
  induction t with
  | ref u r t ih => simp [T.sub, T.upto, ih, rg_le h]
  | arr t ih | own t ih => simpa [T.sub, T.upto] using ih
  | data k rs => simp [T.sub, T.upto, rg_le h]
  | _ => rfl

theorem T.upto_mono {t : T} (h : t.upto n = true) (l : n ≤ m) : t.upto m = true := by
  induction t with
  | ref u r t ih => simp [T.upto] at h ⊢; exact ⟨by omega, ih h.2⟩
  | arr t ih | own t ih => simp [T.upto] at h ⊢; exact ih h
  | data k rs => simp [T.upto] at h ⊢; intro r hr; exact Nat.le_trans (h r hr) l
  | _ => rfl

theorem rg_app {θ : List Nat} (h : r ≤ θ.length) : rg (θ ++ [κ]) r = rg θ r := by
  cases r with
  | zero => rfl
  | succ r => simp only [rg, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
theorem rg_last {θ : List Nat} : rg (θ ++ [κ]) (θ.length + 1) = κ := by simp [rg]

theorem T.sub_app {θ : List Nat} {t : T} (h : t.upto θ.length = true) : t.sub (θ ++ [κ]) = t.sub θ := by
  induction t with
  | ref u r t ih => simp [T.upto] at h; simp [T.sub, rg_app h.1, ih h.2]
  | arr t ih | own t ih => simp [T.upto] at h; simp [T.sub, ih h]
  | data k rs => simp [T.upto] at h; simp only [T.sub, T.data.injEq, true_and]; exact List.map_congr_left fun r hr => rg_app (h r hr)
  | _ => rfl

theorem T.sub_zero {t : T} (h : t.upto 0 = true) : t.sub θ = t := by
  induction t with
  | ref u r t ih => simp [T.upto] at h; simp [T.sub, h.1, ih h.2]
  | arr t ih | own t ih => simp [T.upto] at h; simp [T.sub, ih h]
  | data k rs =>
    simp [T.upto] at h; simp only [T.sub, T.data.injEq, true_and]
    conv => rhs; rw [← List.map_id rs]
    exact List.map_congr_left fun r hr => by simp [h r hr]
  | _ => rfl

theorem parts_sub (D : Decls) (θ rs : List Nat) : D.parts k (rs.map (rg θ)) g = (D.parts k rs g).map (·.map (T.sub θ)) := by
  simp only [Decls.parts, Option.map_map]
  congr 1; funext ts; simp [T.sub_sub, Function.comp_def]

@[simp] theorem T.copy_sub (D : Decls) (t : T) : (t.sub θ).copy D = t.copy D := by
  induction t with
  | arr t ih => simpa [T.sub, T.copy] using ih
  | _ => rfl
@[simp] theorem T.sized_sub (t : T) : (t.sub θ).sized = t.sized := by cases t <;> rfl
@[simp] theorem T.cell_sub (t : T) : (t.sub θ).cell = t.cell := by cases t <;> simp [T.sub, T.cell]

/-! ### Ways -/

/-- Where the way p from a value of type t leads, as the types say. -/
def T.way (D : Decls) : T → List Step → Option T
  | t, [] => some t
  | .data k rs, .part g i :: p => match (D.parts k rs g).bind (·[i]?) with | some t => t.way D p | none => none
  | .arr t, .elem _ :: p => t.way D p
  | _, _ => none

theorem way_append (D : Decls) : ∀ {p t u q}, T.way D t p = some u → t.way D (p ++ q) = u.way D q
  | [], t, u, q, h => by simp [T.way] at h; subst h; rfl
  | s :: p, t, u, q, h => by
    cases t <;> cases s <;> simp only [T.way, List.cons_append] at h ⊢ <;> try (simp at h; done)
    · exact way_append D h
    · split at h
      · next h1 => exact way_append D h
      · simp at h

theorem way_sub {D : Decls} {θ : List Nat} : ∀ {p t u}, T.way D t p = some u → (t.sub θ).way D p = some (u.sub θ)
  | [], t, u, h => by simp [T.way] at h ⊢; rw [h]
  | s :: p, t, u, h => by
    cases t <;> cases s <;> simp only [T.way, T.sub] at h ⊢ <;> try (simp at h; done)
    · exact way_sub h
    · split at h
      · next t' h1 =>
        obtain ⟨ts, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
        rw [parts_sub, h2]
        simp only [Option.map_some, Option.bind_some, List.getElem?_map, h3]
        exact way_sub h
      · simp at h

theorem way_split (D : Decls) : ∀ {p t u q}, T.way D t (p ++ q) = some u → ∃ w, t.way D p = some w ∧ w.way D q = some u
  | [], t, u, q, h => ⟨t, by simp [T.way], h⟩
  | s :: p, t, u, q, h => by
    cases t <;> cases s <;> simp only [T.way, List.cons_append] at h ⊢ <;> try (simp at h; done)
    · exact way_split D h
    · split at h
      · next h1 => exact way_split D h
      · simp at h

theorem way_upto {D : Decls} : ∀ {p t u}, T.way D t p = some u → t.upto d = true → u.upto d = true
  | [], t, u, h, a => by simp [T.way] at h; subst h; exact a
  | s :: p, t, u, h, a => by
    cases t <;> cases s <;> simp only [T.way] at h <;> try (simp at h; done)
    · exact way_upto h (by simpa [T.upto] using a)
    · split at h
      · next t' h1 =>
        refine way_upto h ?_
        obtain ⟨ts, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
        simp only [Decls.parts, Option.map_eq_some_iff] at h2
        obtain ⟨us, _, rfl⟩ := h2
        simp only [List.getElem?_map, Option.map_eq_some_iff] at h3
        obtain ⟨w, _, rfl⟩ := h3
        exact T.sub_upto (by simpa [T.upto] using a) w
      · simp at h

structure Decls.Fine (D : Decls) : Prop where
  sized : ∀ {k rs g ts t}, D.parts k rs g = some ts → t ∈ ts → t.sized = true
  copy : ∀ {k rs g ts t}, D.copies.getD k false = true → D.parts k rs g = some ts → t ∈ ts → t.copy D = true

theorem Decls.ok_fine {D : Decls} (h : D.ok = true) : D.Fine := by
  simp only [Decls.ok, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true_iff_forall_mem, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  have look : ∀ {k rs g ts t}, D.parts k rs g = some ts → t ∈ ts → ∃ vs us u, D.datas[k]? = some vs ∧ us ∈ vs ∧ u ∈ us ∧ t = u.sub rs := by
    intro k rs g ts t h1 h2
    simp only [Decls.parts, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h1
    obtain ⟨us, ⟨vs, a, b⟩, rfl⟩ := h1
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h2
    exact ⟨vs, us, u, a, Array.mem_of_getElem? b, hu, rfl⟩
  constructor
  · intro k rs g ts t h1 h2
    obtain ⟨vs, us, u, a, b, c, rfl⟩ := look h1 h2
    simpa using h.1 vs (Array.mem_of_getElem? a) us b u c
  · intro k rs g ts t h0 h1 h2
    obtain ⟨vs, us, u, a, b, c, rfl⟩ := look h1 h2
    have hk : k < D.datas.size := (Array.getElem?_eq_some_iff.1 a).1
    rcases h.2 k hk with e | e
    · simp [h0] at e
    · simpa using e us (by simpa [a] using b) u c

/-- An array is found nowhere but as the whole of a cell. -/
theorem way_arr {D : Decls} (hD : D.Fine) : ∀ {p t u}, T.way D t p = some (.arr u) → t.cell = true → p = []
  | [], _, _, _, _ => rfl
  | s :: p, t, u, h, c => by
    exfalso
    have no : ∀ (q : List Step) (t : T), t.sized = true → T.way D t q ≠ some (.arr u) := by
      intro q
      induction q with
      | nil => intro t h1 h2; simp [T.way] at h2; subst h2; simp [T.sized] at h1
      | cons s q ih =>
        intro t h1 h2
        cases t <;> cases s <;> simp only [T.way] at h2 <;> try (simp at h2; done)
        · simp [T.sized] at h1
        · split at h2
          · next t' h3 =>
            obtain ⟨ts, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
            exact ih t' (hD.sized h4 (List.mem_of_getElem? h5)) h2
          · simp at h2
    cases t with
    | arr t => cases s <;> simp only [T.way] at h <;> first | exact no p t (by simpa [T.cell] using c) h | simp at h
    | _ => exact no _ _ rfl h

theorem way_copy {D : Decls} (hD : D.Fine) : ∀ {p t u}, T.way D t p = some u → t.copy D = true → u.copy D = true
  | [], t, u, h, a => by simp [T.way] at h; subst h; exact a
  | s :: p, t, u, h, a => by
    cases t <;> cases s <;> simp only [T.way] at h <;> try (simp at h; done)
    · exact way_copy hD h (by simpa [T.copy] using a)
    · split at h
      · next t' h1 =>
        obtain ⟨ts, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
        exact way_copy hD h (hD.copy (by simpa [T.copy] using a) h2 (List.mem_of_getElem? h3))
      · simp at h

theorem nth_eq (vs : List V) (i : Nat) (p : List Step) : V.nth vs i p = (vs[i]?).bind (·.at p) := by
  induction vs generalizing i with
  | nil => simp [V.nth]
  | cons v vs ih => cases i <;> simp [V.nth, ih]

theorem at_append : ∀ (p q : List Step) (v : V), v.at (p ++ q) = (v.at p).bind (·.at q)
  | [], q, v => by simp [V.at]
  | s :: p, q, v => by
    cases v <;> cases s <;> simp only [V.at, List.cons_append, nth_eq, Option.bind_none]
    · split
      · rw [Option.bind_assoc]; congr 1; funext w; exact at_append p q w
      · simp
    · rw [Option.bind_assoc]; congr 1; funext w; exact at_append p q w

/-- A pointer. -/
def V.isPtr : V → Bool | .ptr .. | .cut .. => true | _ => false

/-- What is where after x was put at p. -/
theorem put_at : ∀ {p : List Step} {v x w : V}, v.put p x = some w →
    (∀ q, w.at (p ++ q) = x.at q) ∧
    (∀ π, ¬ p <+: π → ∀ r, r.isPtr = true → (w.at π = some r ↔ v.at π = some r)) ∧
    (∀ π, ¬ p <+: π → (v.at π).isSome → (w.at π).isSome)
  | [], v, x, w, h => by
    simp [V.put] at h; subst h
    exact ⟨fun q => rfl, fun π h => absurd (List.nil_prefix) h, fun π h => absurd (List.nil_prefix) h⟩
  | s :: p, v, x, w, h => by
    have step : ∀ (vs : List V) (i : Nat) (v' w' : V), vs[i]? = some v' → v'.put p x = some w' →
        (∀ q, V.nth (vs.set i w') i (p ++ q) = x.at q) ∧
        (∀ j π, ¬ (j = i ∧ p <+: π) → ∀ r, r.isPtr = true → (V.nth (vs.set i w') j π = some r ↔ V.nth vs j π = some r)) ∧
        (∀ j π, ¬ (j = i ∧ p <+: π) → (V.nth vs j π).isSome → (V.nth (vs.set i w') j π).isSome) := by
      intro vs i v' w' h1 h2
      obtain ⟨a, b, c⟩ := put_at h2
      have hl := (List.getElem?_eq_some_iff.1 h1).1
      refine ⟨fun q => by simp [nth_eq, hl, a], fun j π hj r hr => ?_, fun j π hj => ?_⟩
      · by_cases e : j = i
        · subst e; simp only [nth_eq, List.getElem?_set_self hl, h1, Option.bind_some]; exact b π (fun h => hj ⟨rfl, h⟩) r hr
        · simp only [nth_eq, List.getElem?_set_ne (Ne.symm e)]
      · by_cases e : j = i
        · subst e; simp only [nth_eq, List.getElem?_set_self hl, h1, Option.bind_some]; exact c π (fun h => hj ⟨rfl, h⟩)
        · simp only [nth_eq, List.getElem?_set_ne (Ne.symm e)]; exact id
    cases v with
    | data g vs =>
      cases s with
      | elem i => simp [V.put] at h
      | part g' i =>
        simp only [V.put] at h
        split at h
        next e =>
          subst e
          split at h <;> simp at h
          next v' hv =>
            obtain ⟨w', hw, rfl⟩ := h
            obtain ⟨a, b, c⟩ := step vs i v' w' hv hw
            refine ⟨fun q => by simp only [List.cons_append, V.at, if_true]; exact a q, fun π hn r hr => ?_, fun π hn => ?_⟩
            · cases π with
              | nil => simp only [V.at, Option.some.injEq]; constructor <;> (intro h; subst h; simp [V.isPtr] at hr)
              | cons s' π =>
                cases s' with
                | elem j => simp [V.at]
                | part g' j =>
                  simp only [V.at]
                  split
                  · next e => subst e; exact b j π (fun ⟨e, h⟩ => hn (by subst e; exact List.cons_prefix_cons.2 ⟨rfl, h⟩)) r hr
                  · simp
            · cases π with
              | nil => simp [V.at]
              | cons s' π =>
                cases s' with
                | elem j => simp [V.at]
                | part g' j =>
                  simp only [V.at]
                  split
                  · next e => subst e; exact c j π (fun ⟨e, h⟩ => hn (by subst e; exact List.cons_prefix_cons.2 ⟨rfl, h⟩))
                  · simp
        next => simp at h
    | arr vs =>
      cases s with
      | part g i => simp [V.put] at h
      | elem i =>
        simp only [V.put] at h
        split at h <;> simp at h
        next v' hv =>
          obtain ⟨w', hw, rfl⟩ := h
          obtain ⟨a, b, c⟩ := step vs i v' w' hv hw
          refine ⟨fun q => by simp only [List.cons_append, V.at]; exact a q, fun π hn r hr => ?_, fun π hn => ?_⟩
          · cases π with
            | nil => simp only [V.at, Option.some.injEq]; constructor <;> (intro h; subst h; simp [V.isPtr] at hr)
            | cons s' π =>
              cases s' with
              | part g' j => simp [V.at]
              | elem j => simp only [V.at]; exact b j π (fun ⟨e, h⟩ => hn (by subst e; exact List.cons_prefix_cons.2 ⟨rfl, h⟩)) r hr
          · cases π with
            | nil => simp [V.at]
            | cons s' π =>
              cases s' with
              | part g' j => simp [V.at]
              | elem j => simp only [V.at]; exact c j π (fun ⟨e, h⟩ => hn (by subst e; exact List.cons_prefix_cons.2 ⟨rfl, h⟩))
    | _ => simp [V.put] at h

/-- Where something is, something can be put. -/
theorem put_some : ∀ {p : List Step} {v : V} (x : V), (v.at p).isSome → ∃ w, v.put p x = some w
  | [], v, x, _ => ⟨x, by simp [V.put]⟩
  | s :: p, v, x, h => by
    cases v with
    | data g vs =>
      cases s with
      | elem i => simp [V.at] at h
      | part g' i =>
        simp only [V.at, nth_eq] at h
        split at h
        next e =>
          subst e
          cases hv : vs[i]? with
          | none => simp [hv] at h
          | some v' => simp only [hv, Option.bind_some] at h; obtain ⟨w, hw⟩ := put_some x h; exact ⟨_, by simp [V.put, hv, hw]; rfl⟩
        next => simp at h
    | arr vs =>
      cases s with
      | part g i => simp [V.at] at h
      | elem i =>
        simp only [V.at, nth_eq] at h
        cases hv : vs[i]? with
        | none => simp [hv] at h
        | some v' => simp only [hv, Option.bind_some] at h; obtain ⟨w, hw⟩ := put_some x h; exact ⟨_, by simp [V.put, hv, hw]; rfl⟩
    | _ => simp [V.at] at h

/-! ### Types of values -/

/-- What is known of the cells: their types; which can still be reached; their regions; which pointers in them are lent, until when, to be changed or not. -/
structure Gh where
  M : Nat → T
  lv : Nat → Prop
  H : Nat → Nat
  hm : Nat → List Step → Option (Nat × Bool)

inductive Has (P : Prog) (G : Gh) : V → T → Prop where
  | int : inRange w s n = true → Has P G (.int n) (.num w s)
  | bit : Has P G (.bit b) .bool
  | unit : Has P G .unit .unit
  | flt : Has P G (.flt n) (.float w)
  | data : P.D.parts k rs g = some ts → vs.length = ts.length → (∀ (i : Nat) v t, vs[i]? = some v → ts[i]? = some t → Has P G v t) → Has P G (.data g vs) (.data k rs)
  | arr : (∀ (i : Nat) v, vs[i]? = some v → Has P G v t) → Has P G (.arr vs) (.arr t)
  | fn {f k : Nat} : P.fns[f]? = some g → P.D.fns[k]? = some g.sig → Has P G (.fn f) (.fn k)
  | ref {c : Nat} : G.lv c → (G.M c).way P.D p = some t → G.H c ≤ r → (G.M c).upto r = true → Has P G (.ptr c p) (.ref u r t)
  -- (a part with nothing in it leads nowhere)
  | cut {c : Nat} : (0 < n → G.lv c ∧ G.M c = .arr t ∧ G.H c ≤ r ∧ (G.M c).upto r = true) → Has P G (.cut c o n) (.ref u r (.arr t))
  | own {c : Nat} : G.lv c → G.M c = t → G.H c = 0 → Has P G (.ptr c []) (.own t)

theorem Has.num (h : Has P G v (.num w s)) : ∃ n, v = .int n ∧ inRange w s n = true := by cases h; exact ⟨_, rfl, by assumption⟩
theorem Has.bool (h : Has P G v .bool) : ∃ b, v = .bit b := by cases h; exact ⟨_, rfl⟩
theorem Has.elems (h : Has P G v (.arr t)) : ∃ vs, v = .arr vs ∧ ∀ (i : Nat) w, vs[i]? = some w → Has P G w t := by cases h; exact ⟨_, rfl, by assumption⟩
theorem Has.made (h : Has P G v (.data k rs)) : ∃ g vs ts, v = .data g vs ∧ P.D.parts k rs g = some ts ∧ vs.length = ts.length ∧
    ∀ (i : Nat) v t, vs[i]? = some v → ts[i]? = some t → Has P G v t := by cases h; exact ⟨_, _, _, rfl, by assumption, by assumption, by assumption⟩
theorem Has.func (h : Has P G v (.fn k)) : ∃ f g, v = .fn f ∧ P.fns[f]? = some g ∧ P.D.fns[k]? = some g.sig := by cases h; exact ⟨_, _, rfl, by assumption, by assumption⟩
theorem Has.owned (h : Has P G v (.own t)) : ∃ c, v = .ptr c [] ∧ G.lv c ∧ G.M c = t ∧ G.H c = 0 := by cases h; exact ⟨_, rfl, by assumption, by assumption, by assumption⟩
theorem Has.refd (h : Has P G v (.ref u r t)) :
    (∃ c p, v = .ptr c p ∧ G.lv c ∧ (G.M c).way P.D p = some t ∧ G.H c ≤ r ∧ (G.M c).upto r = true) ∨
    (∃ c o n t', v = .cut c o n ∧ t = .arr t' ∧ (0 < n → G.lv c ∧ G.M c = .arr t' ∧ G.H c ≤ r ∧ (G.M c).upto r = true)) := by
  cases h with
  | ref a b c d => exact .inl ⟨_, _, rfl, a, b, c, d⟩
  | cut a => exact .inr ⟨_, _, _, _, rfl, rfl, a⟩

/-- Does the arrow need cell c? -/
def V.to : V → Nat → Prop | .ptr c _, c' => c = c' | .cut c _ n, c' => c = c' ∧ 0 < n | _, _ => False

theorem Has.tgt (h : Has P G q t) (e : t.pt.isSome) (u : t.upto d = true) (a : q.to c) : G.lv c ∧ G.H c ≤ d ∧ (G.M c).upto d = true := by
  cases h <;> simp [T.pt] at e <;> simp [T.upto] at u <;> simp only [V.to] at a
  case ref h1 h2 h3 h4 => subst a; exact ⟨h1, by omega, T.upto_mono h4 u.1⟩
  case cut h => obtain ⟨rfl, a⟩ := a; obtain ⟨h1, h2, h3, h4⟩ := h a; exact ⟨h1, by omega, T.upto_mono h4 u.1⟩
  case own h1 h2 h3 => subst a; exact ⟨h1, by omega, by rw [h2]; exact u⟩

/-- Types stay true when the cells that the arrows of a value lead to stay what they are. -/
theorem Has.keep {G G' : Gh} (h : Has P G v t)
    (e : ∀ π t' q c, t.way P.D π = some t' → v.at π = some q → t'.pt.isSome → q.to c → G.lv c → G'.lv c ∧ G'.M c = G.M c ∧ G'.H c = G.H c) : Has P G' v t := by
  induction h with
  | int h => exact .int h
  | bit => exact .bit
  | unit => exact .unit
  | flt => exact .flt
  | @data k' rs g ts vs a b _ ih =>
    refine .data a b fun i v t h1 h2 => ih i v t h1 h2 fun π t' q c x y => e (.part g i :: π) t' q c (by simp [T.way, a, h2, x]) (by simp [V.at, nth_eq, h1, y])
  | arr _ ih => exact .arr fun i v h => ih i v h fun π t' q c x y => e (.elem i :: π) t' q c (by simp [T.way, x]) (by simp [V.at, nth_eq, h, y])
  | fn a b => exact .fn a b
  | ref a b c' f =>
    obtain ⟨x, y, z⟩ := e [] _ _ _ rfl rfl rfl rfl a
    exact .ref x (y ▸ b) (z ▸ c') (y ▸ f)
  | cut a =>
    refine .cut fun h => ?_
    obtain ⟨a, b, c', f⟩ := a h
    obtain ⟨x, y, z⟩ := e [] _ _ _ rfl rfl rfl ⟨rfl, h⟩ a
    exact ⟨x, y ▸ b, z ▸ c', y ▸ f⟩
  | own a b c' =>
    obtain ⟨x, y, z⟩ := e [] _ _ _ rfl rfl rfl rfl a
    exact .own x (y ▸ b) (z ▸ c')

/-- The cells of G are in G' too. -/
def Ext (G G' : Gh) : Prop := ∀ c, G.lv c → G'.lv c ∧ G'.M c = G.M c ∧ G'.H c = G.H c
theorem Ext.refl : Ext G G := fun _ h => ⟨h, rfl, rfl⟩
theorem Has.ext (h : Has P G v t) (e : Ext G G') : Has P G' v t := h.keep fun _ _ _ c _ _ _ _ a => e c a

theorem at_has : ∀ {p v t u w}, Has P G v t → t.way P.D p = some u → v.at p = some w → Has P G w u
  | [], v, t, u, w, h, a, b => by simp [T.way] at a; simp [V.at] at b; subst a b; exact h
  | s :: p, v, t, u, w, h, a, b => by
    cases t <;> cases s <;> simp only [T.way] at a <;> try (simp at a; done)
    next t i =>
      obtain ⟨vs, rfl, hv⟩ := h.elems
      simp only [V.at, nth_eq, Option.bind_eq_some_iff] at b
      obtain ⟨v', h1, h2⟩ := b
      exact at_has (hv i v' h1) a h2
    next k rs g i =>
      obtain ⟨g', vs, ts, rfl, h1, _, h2⟩ := h.made
      simp only [V.at, nth_eq] at b
      split at b
      next e =>
        subst e
        rw [h1] at a
        obtain ⟨v', h3, h4⟩ := Option.bind_eq_some_iff.1 b
        split at a
        · next t' h5 => exact at_has (h2 i v' t' h3 h5) a h4
        · simp at a
      next => simp at b

theorem put_has : ∀ {p v t u x w}, Has P G v t → t.way P.D p = some u → Has P G x u → v.put p x = some w → Has P G w t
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
    next k rs g i =>
      obtain ⟨g', vs, ts, rfl, h1, h0, h2⟩ := h.made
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
            refine .data h1 (by simp [h0]) fun j v2 t2 a1 a2 => ?_
            by_cases e : i = j
            · subst e
              have hl := (List.getElem?_eq_some_iff.1 hv).1
              simp [hl] at a1
              have : t' = t2 := by simpa [a2] using ht.symm
              subst this a1
              exact put_has (h2 i v' t' hv ht) a hx hw
            · rw [List.getElem?_set_ne e] at a1; exact h2 j v2 t2 a1 a2
        next => simp at a
      next => simp at b

/-! ### Arrows -/

/-- Unique? -/
def T.uq (t : T) : Bool := match t.pt with | some (u, _, _) => u | none => false
/-- Until when it is good, by one more; 0 for one that owns: nothing is ever lent to that. -/
def T.life : T → Nat | .ref _ r _ => r + 1 | _ => 0
theorem T.life_le {t : T} (h : t.upto d = true) : t.life ≤ d + 1 := by cases t <;> simp_all [T.life, T.upto]
theorem T.copy_uq {t : T} (h : t.copy D = true) : t.uq = false := by cases t <;> simp_all [T.uq, T.pt, T.copy]

/-- A variable while the program runs: its value, its type, and until when it is lent. One that was moved is none. -/
structure Sl where
  v : V
  t : T
  m : Option (Nat × Bool)

/-- Where an arrow starts: in a variable, or in a cell. -/
inductive Loc (ι : Type) where | var (i : ι) (π : List Step) | cell (c : Nat) (π : List Step)

abbrev Mem := List Cell
def look (m : Mem) (c : Nat) (p : List Step) : Option V := ((m[c]?).bind (·.v)).bind (·.at p)
theorem St.at_look (s : St) : s.at c p = look s.mem c p := rfl

/-- Arrow p, of type t, starts at the place; it is lent as the last part says. -/
inductive Occ (P : Prog) (S : ι → Option Sl) (m : Mem) (G : Gh) : Loc ι → V → T → Option (Nat × Bool) → Prop where
  | var {s : Sl} : S i = some s → s.t.way P.D π = some t → s.v.at π = some p → t.pt.isSome → k = (if π = [] then s.m else none) → Occ P S m G (.var i π) p t k
  | cell : G.lv c → (G.M c).way P.D π = some t → look m c π = some p → t.pt.isSome → Occ P S m G (.cell c π) p t (G.hm c π)

/-- Does the arrow cover the place π of cell c? -/
def Cov : V → Nat → List Step → Prop
  | .ptr c p, c', π => c = c' ∧ p <+: π
  | .cut c o n, c', π => c = c' ∧ ∃ i, o ≤ i ∧ i < o + n ∧ [.elem i] <+: π
  | _, _, _ => False
def Sb (p q : V) : Prop := ∀ c π, Cov p c π → Cov q c π
def Meet (p q : V) : Prop := ∃ c π, Cov p c π ∧ Cov q c π
theorem Sb.refl : Sb p p := fun _ _ h => h
theorem Sb.trans (a : Sb p q) (b : Sb q r) : Sb p r := fun c π h => b c π (a c π h)
theorem Meet.symm (h : Meet p q) : Meet q p := by obtain ⟨c, π, a, b⟩ := h; exact ⟨c, π, b, a⟩
theorem Meet.sb (h : Meet p q) (a : Sb p p') (b : Sb q q') : Meet p' q' := by obtain ⟨c, π, x, y⟩ := h; exact ⟨c, π, a _ _ x, b _ _ y⟩

/-- The first arrow is lent for as long as the second is good, and that leads to a part of what the first leads to. -/
def Lent (k : Option (Nat × Bool)) (p : V) (t' : T) (p' : V) : Prop :=
  ∃ κ u, k = some (κ, u) ∧ κ < t'.life ∧ Sb p' p ∧ (t'.uq = true → u = true)

/-- Is what the arrow leads to there? -/
def Here (m : Mem) : V → Prop
  | .ptr c p => (look m c p).isSome
  | .cut c o n => 0 < n → ∃ vs, look m c [] = some (.arr vs) ∧ o + n ≤ vs.length
  | _ => True

/-- Places that are to stay as they are (Z), what stands there, and how many regions there were when that was asked for. This is a frame around a run: a proof picks it, no program knows of it.
Where Z is empty it says nothing. -/
class Fz where
  Z : Nat → List Step → Prop
  M0 : Nat → List Step → Option V
  d0 : Nat
  ext : ∀ c π π', Z c π → Z c (π ++ π')
/-- Nothing is asked to stay. -/
abbrev Fz.none : Fz := ⟨fun _ _ => False, fun _ _ => Option.none, 0, fun _ _ _ h => h⟩
variable [Fz]

structure Inv (P : Prog) (d : Nat) (S : ι → Option Sl) (m : Mem) (G : Gh) : Prop where
  ty : ∀ i s, S i = some s → Has P G s.v s.t ∧ s.t.upto d = true
  cel : ∀ c, G.lv c → ∃ v, m[c]? = some ⟨some v, G.H c, G.M c⟩ ∧ Has P G v (G.M c) ∧ (G.M c).upto d = true ∧ (G.M c).cell = true ∧ G.H c ≤ d
  al : ∀ l p t k l' p' t' k', Occ P S m G l p t k → Occ P S m G l' p' t' k' → l ≠ l' → t.uq = true → Meet p p' → Lent k p t' p' ∨ (t'.uq = true ∧ Lent k' p' t p)
  cov : ∀ c π κ u l p t k, G.hm c π = some (κ, u) → G.lv c → Occ P S m G l p t k → Cov p c π →
    (t.uq = true ∧ ∃ κ' u', k = some (κ', u') ∧ κ' ≤ κ ∧ (u = true → u' = true)) ∨ (t.uq = false ∧ u = false)
  here : ∀ l p t k, Occ P S m G l p t k → Here m p
  lk : ∀ l p t κ u, Occ P S m G l p t (some (κ, u)) → κ ≤ d ∧ t.uq = true
  dz : Fz.d0 ≤ d
  fz : ∀ c π, Fz.Z c π → G.lv c ∧ G.H c ≤ Fz.d0 ∧ (G.M c).upto Fz.d0 = true ∧ look m c π = Fz.M0 c π
  /-- a unique arrow that leads there starts there too, or is lent for longer than all this lasts -/
  away : ∀ l p t k c π, Occ P S m G l p t k → t.uq = true → Cov p c π → Fz.Z c π → (∃ c' π', l = .cell c' π' ∧ Fz.Z c' π') ∨ ∃ κ u, k = some (κ, u) ∧ κ ≤ Fz.d0

variable {ι ι' : Type} {S : ι → Option Sl} {S' : ι' → Option Sl} {m m' : Mem} {G G' : Gh} {d d' : Nat}

theorem Inv.clear (I : Inv P d S m G) (o : Occ P S m G (.var i π0) p t none) (u : t.uq = true) (h : Cov p c π) : ¬ Fz.Z c π := by
  intro z
  rcases I.away _ _ _ _ _ _ o u h z with ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ <;> simp at e

theorem Occ.upto (I : Inv P d S m G) (h : Occ P S m G l p t k) : t.upto d = true := by
  cases h with
  | var a b _ _ _ => exact way_upto b (I.ty _ _ a).2
  | cell a b _ _ => obtain ⟨_, _, _, h, _⟩ := I.cel _ a; exact way_upto b h
theorem Occ.has (I : Inv P d S m G) (h : Occ P S m G l p t k) : Has P G p t := by
  cases h with
  | var a b c _ _ => exact at_has (I.ty _ _ a).1 b c
  | cell a b c _ => obtain ⟨v, e, h, _⟩ := I.cel _ a; simp [look, e] at c; exact at_has h b c
theorem Has.isPtr (h : Has P G p t) (e : t.pt.isSome) : p.isPtr = true := by cases h <;> simp_all [T.pt, V.isPtr]
theorem Occ.isPtr (I : Inv P d S m G) (h : Occ P S m G l p t k) : p.isPtr = true := by
  refine (h.has I).isPtr ?_
  cases h with
  | var _ _ _ e _ => exact e
  | cell _ _ _ e => exact e

/-- The arrows after a step come each from one before (f): to no more than that led to, for no longer, and no unique one from the same as another that meets it. -/
theorem Inv.move (I : Inv P d S m G) (f : Loc ι' → Loc ι)
    (ty : ∀ i s, S' i = some s → Has P G' s.v s.t ∧ s.t.upto d' = true)
    (cel : ∀ c, G'.lv c → ∃ v, m'[c]? = some ⟨some v, G'.H c, G'.M c⟩ ∧ Has P G' v (G'.M c) ∧ (G'.M c).upto d' = true ∧ (G'.M c).cell = true ∧ G'.H c ≤ d')
    (dd : d ≤ d')
    (occ : ∀ l p t k, Occ P S' m' G' l p t k → ∃ p0 t0, Occ P S m G (f l) p0 t0 k ∧ Sb p p0 ∧ (t.uq = true → t0.uq = true) ∧ t0.life ≤ t.life ∧ (k ≠ none → p = p0 ∧ t = t0))
    (inj : ∀ l p t k l' p' t' k', Occ P S' m' G' l p t k → Occ P S' m' G' l' p' t' k' → l ≠ l' → t.uq = true → Meet p p' → f l ≠ f l')
    (hm : ∀ c π x, G'.hm c π = some x → G'.lv c → G.hm c π = some x ∧ G.lv c)
    (here : ∀ l p t k, Occ P S' m' G' l p t k → Here m' p)
    (fz : ∀ c π, Fz.Z c π → G.lv c → G'.lv c ∧ G'.H c = G.H c ∧ G'.M c = G.M c ∧ look m' c π = look m c π)
    (fl : ∀ l p t k c π, Occ P S' m' G' l p t k → t.uq = true → f l = .cell c π → Fz.Z c π → l = .cell c π) : Inv P d' S' m' G' where
  dz := Nat.le_trans I.dz dd
  fz := by
    intro c π z
    obtain ⟨a, b, c', e⟩ := I.fz c π z
    obtain ⟨a', b', c1, e'⟩ := fz c π z a
    exact ⟨a', by rw [b']; exact b, by rw [c1]; exact c', by rw [e', e]⟩
  away := by
    intro l p t k c π o u h z
    obtain ⟨q, s, a, b, c', _⟩ := occ _ _ _ _ o
    rcases I.away _ _ _ _ _ _ a (c' u) (b _ _ h) z with ⟨c1, π1, e, z'⟩ | e
    · exact .inl ⟨c1, π1, fl _ _ _ _ _ _ o u e z', z'⟩
    · exact .inr e
  ty := ty
  cel := cel
  here := here
  al := by
    intro l p t k l' p' t' k' h h' n u M
    obtain ⟨q, s, a, b, c, e, z⟩ := occ _ _ _ _ h
    obtain ⟨q', s', a', b', c', e', z'⟩ := occ _ _ _ _ h'
    rcases I.al _ _ _ _ _ _ _ _ a a' (inj _ _ _ _ _ _ _ _ h h' n u M) (c u) (M.sb b b') with ⟨κ, w, rfl, h1, h2, h3⟩ | ⟨h0, κ, w, rfl, h1, h2, h3⟩
    · obtain ⟨rfl, rfl⟩ := z (by simp)
      exact .inl ⟨κ, w, rfl, by omega, b'.trans h2, fun h => h3 (c' h)⟩
    · obtain ⟨rfl, rfl⟩ := z' (by simp)
      exact .inr ⟨h0, κ, w, rfl, by omega, b.trans h2, fun h => h3 (c h)⟩
  cov := by
    intro c π κ u l p t k h1 h2 h3 h4
    obtain ⟨q, s, a, b, c', e, z⟩ := occ _ _ _ _ h3
    obtain ⟨h5, h6⟩ := hm _ _ _ h1 h2
    rcases I.cov _ _ _ _ _ _ _ _ h5 h6 a (b _ _ h4) with ⟨x, κ', u', rfl, y⟩ | ⟨x, y⟩
    · obtain ⟨rfl, rfl⟩ := z (by simp)
      exact .inl ⟨x, κ', u', rfl, y⟩
    · refine .inr ⟨?_, y⟩
      cases e : t.uq with
      | false => rfl
      | true => simp [c' e] at x
  lk := by
    intro l p t κ u h
    obtain ⟨q, s, a, _, _, _, z⟩ := occ _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := z (by simp)
    have := I.lk _ _ _ _ _ a
    exact ⟨by omega, this.2⟩

/-- The same variables under other names; one may be there twice if it can be copied. -/
theorem Inv.pull (hD : P.D.Fine) (I : Inv P d S m G) (g : ι' → ι) (h : ∀ i s, S' i = some s → S (g i) = some s)
    (inj : ∀ i s j s', S' i = some s → S' j = some s' → g i = g j → i = j ∨ s.t.copy P.D = true) : Inv P d S' m G := by
  refine I.move (fun | .var i π => .var (g i) π | .cell c π => .cell c π) (fun i s e => I.ty _ _ (h i s e)) I.cel (Nat.le_refl _) ?_ ?_ (fun _ _ _ a b => ⟨a, b⟩) ?_ ?_ ?_
  · intro l p t k o
    refine ⟨p, t, ?_, .refl, id, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
    cases o with
    | var a b c e z => exact .var (h _ _ a) b c e z
    | cell a b c e => exact .cell a b c e
  · intro l p t k l' p' t' k' o o' n u _ e
    cases o with
    | var a b c _ _ =>
      cases o' with
      | var a' b' c' _ _ =>
        simp only [Loc.var.injEq] at e
        rcases inj _ _ _ _ a a' e.1 with rfl | hc
        · exact n (by rw [e.2])
        · have := T.copy_uq (way_copy hD b hc); simp [this] at u
      | cell => simp at e
    | cell =>
      cases o' with
      | var => simp at e
      | cell => simp at e; exact n (by simp [e])
  · intro l p t k o
    refine I.here (match l with | .var i π => .var (g i) π | .cell c π => .cell c π) p t k ?_
    cases o with
    | var a b c e z => exact .var (h _ _ a) b c e z
    | cell a b c e => exact .cell a b c e
  · exact fun _ _ _ h => ⟨h, rfl, rfl, rfl⟩
  · intro l p t k c π _ _ e _; cases l <;> simp at e; simpa using e
end Ki.Own
