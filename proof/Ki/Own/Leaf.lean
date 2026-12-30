import Ki.Own.Frame
/-!
# A step with nothing inside does what the checker says
-/
namespace Ki.Own
set_option linter.unusedSectionVars false
variable {P : Prog} {ι κ : Type} {R : ι → Option Sl} {K : κ → Option Sl} {m : Mem} {G : Gh} {d : Nat} {xs : List (T × V)} {θ : List Nat} {Γ Δ Γ' : Env} {ρ : List V}
variable [Fz]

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

/-! ### What is asked of the world -/

/-- v is of the type, and holds no arrow. -/
def Plain (P : Prog) (v : V) (t : T) : Prop := ∀ G θ, Has P G v (t.sub θ) ∧ Bare P (t.sub θ) v

/-- The world answers with values of the type it is asked for (a reference: with what the new cell it leads to holds), and changes cells only as `Tame` says. -/
def World.Good (P : Prog) (W : World) : Prop := ∀ n k vs ts t m v m', primOk P k ts t = true → vs.length = ts.length → W n k vs t m = some (v, m') →
  m'.length = m.length ∧ (∀ (c : Nat) k v, m[c]? = some k → m'[c]? = some v → Tame P k v) ∧ Plain P v (match t.fresh with | some (_, u) => u | none => t)

/-- What can be written with the values vs of the types ts: where a unique pointer in one of them leads, and one that is found there, and so on. -/
inductive Write (P : Prog) (m : Mem) (ts : List T) (vs : List V) : Nat → List Step → Prop where
  | var {i : Nat} : ts[i]? = some t → vs[i]? = some v → t.way P.D π0 = some u → u.uq = true → v.at π0 = some p → Cov p c π → Write P m ts vs c π
  | cell {c' : Nat} {k : Cell} : Write P m ts vs c' π' → m[c']? = some k → k.ty.way P.D π' = some u → u.uq = true → look m c' π' = some p → Cov p c π → Write P m ts vs c π

/-- What the world leaves in memory: the types and the regions of the cells stay. -/
abbrev left (m : Mem) (vs : List (Option V)) : Mem := List.zipWith (fun (k : Cell) v => { k with v }) m vs

/-- The world leaves what is to stay as it is, if nothing it is given can write there. -/
def World.Calm (P : Prog) (W : World) : Prop := ∀ n k vs ts t m v m', primOk P k ts t = true → vs.length = ts.length → W n k vs t m = some (v, m') →
  (∀ c π, Write P m ts vs c π → ¬ Fz.Z c π) → ∀ c π, Fz.Z c π → look (left m m') c π = look m c π

/-! ### Where a function is -/

/-- The regions of the text, and those they are. -/
structure Rel (x : At) (θ : List Nat) (d : Nat) : Prop where
  len : θ.length = x.n
  np : x.np ≤ x.n
  le : ∀ r ∈ θ, r ≤ d
  ord : ∀ a b, x.np < b → b ≤ x.n → a < b → rg θ a ≤ rg θ b
  out : ∀ a b, (a, b) ∈ x.outl → a ≤ x.n ∧ b ≤ x.n ∧ rg θ a ≤ rg θ b

theorem Rel.over {x : At} (h : Rel x θ d) (e : x.over a b = true) : rg θ a ≤ rg θ b := by
  simp only [At.over, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at e
  obtain ⟨h1, ((h2 | h2) | h2) | h2⟩ := e
  · rw [h2]; exact Nat.le_refl _
  · subst h2; simp
  · exact h.ord a b h2.1 h1 h2.2
  · exact (h.out a b h2).2.2
theorem Rel.overT {x : At} (h : Rel x θ d) {t : T} (e : t.over x r = true) : (t.sub θ).upto (rg θ r) = true := by
  induction t with
  | ref u a t ih => simp [T.over] at e; simp [T.sub, T.upto, h.over e.1, ih e.2]
  | arr t ih | own t ih => simp [T.over] at e; simpa [T.sub, T.upto] using ih e
  | data k rs => simp [T.over] at e; simp [T.sub, T.upto]; exact fun r hr => h.over (e r hr)
  | _ => rfl

theorem pt_sub {t : T} (h : t.pt = some (b, r, t')) : (t.sub θ).pt = some (b, rg θ r, t'.sub θ) := by
  cases t <;> simp only [T.pt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- No operands yet. -/
theorem Inv.ops (I : Inv P d R m G) : Inv P d (Fr [] R) m G := by
  refine I.move (fun | .var (.inr i) π => .var i π | .cell c π => .cell c π | .var (.inl _) π => .cell 0 π) ?_ I.cel (Nat.le_refl _) ?_ ?_ (fun _ _ _ a b => ⟨a, b⟩) ?_ (fun _ _ _ h => ⟨h, rfl, rfl, rfl⟩) ?_
  · rintro (i | i) s e
    · simp [sl] at e
    · exact I.ty i s e
  · intro l p t k o
    refine ⟨p, t, ?_, .refl, id, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
    cases o with
    | @var i π t p k s a b c e z => cases i with
      | inl i => simp [sl] at a
      | inr i => exact .var (s := s) a b c e z
    | cell a b c e => exact .cell a b c e
  · intro l p t k l' p' t' k' o o' n _ _
    cases o with
    | @var i π t p k s a b c e z => cases i with
      | inl i => simp [sl] at a
      | inr i => cases o' with
        | @var i' π' t p k s a b c e z => cases i' with
          | inl i => simp [sl] at a
          | inr i' => simpa using n
        | cell => simp
    | cell a b c e => cases o' with
      | @var i' π' t p k s a b c e z => cases i' with
        | inl i => simp [sl] at a
        | inr i' => simp
      | cell => simpa using n
  · intro l p t k o
    cases o with
    | @var i π t p k s a b c e z => cases i with
      | inl i => simp [sl] at a
      | inr i => exact I.here _ _ _ _ (.var (s := s) a b c e z)
    | cell a b c e => exact I.here _ _ _ _ (.cell a b c e)
  · intro l p t k c1 π1 o _ E _
    cases o with
    | @var i π t p k s a b c e z => cases i with
      | inl i => simp [sl] at a
      | inr i => simp at E
    | cell => simpa using E

/-! ### Operands -/

theorem Inv.at_ty (I : Inv P d (Fr xs R) m G) {i : Nat} (h : xs[i]? = some (t, v)) : Has P G v t ∧ t.upto d = true :=
  I.ty (.inl i) ⟨v, t, none⟩ (by simp [sl, h])
theorem Inv.at_occ (_ : Inv P d (Fr xs R) m G) {i : Nat} (h : xs[i]? = some (t, v)) (a : t.way P.D π = some u) (b : v.at π = some q) (e : u.pt.isSome) :
    Occ P (Fr xs R) m G (.var (.inl i) π) q u none := .var (s := ⟨v, t, none⟩) (by simp [sl, h]) a b e (by simp)

/-- One more operand that holds no arrow. -/
theorem Inv.also {v : V} (I : Inv P d (Fr xs R) m G) (h : Bare P t v) (ty : Has P G v t) (u : t.upto d = true) : Inv P d (Fr (xs ++ [(t, v)]) R) m G := by
  have get : ∀ (i : Nat) (x : T × V), (xs ++ [(t, v)])[i]? = some x → xs[i]? = some x ∨ x = (t, v) := by
    intro i x e
    by_cases hi : i < xs.length
    · rw [List.getElem?_append_left hi] at e; exact .inl e
    · rw [List.getElem?_append_right (by omega)] at e
      cases hx : i - xs.length <;> rw [hx] at e <;> simp at e; exact .inr e.symm
  refine I.build (f := fun i π => .var (.inl i) π) ⟨?_, ?_⟩ ?_
  · intro i x π u q a b c e
    rcases get i x a with a | rfl
    · exact ⟨I.at_occ a b c e, .inl trivial⟩
    · exact (h _ _ _ b c e).elim
  · intro i x π u q i' x' π' u' q' _ _ _ _ _ _ _ _ _ n e; simp at e; rcases n with n | n
    · exact n e.1
    · exact n e.2
  · intro i x a
    rcases get i x a with a | rfl
    · exact I.at_ty a
    · exact ⟨ty, u⟩

def Step.ix : Step → Nat | .part _ i => i | .elem i => i
/-- Of a value made of all operands, each at a place of its own. -/
def spread (_ : Nat) : List Step → Loc (Nat ⊕ ι) | s :: π => .var (.inl s.ix) π | [] => .cell 0 []
theorem Inv.all (I : Inv P d (Fr xs R) m G) {w : V} (st : Nat → Step) (hs : ∀ i, (st i).ix = i)
    (h : ∀ π u q, t.way P.D π = some u → w.at π = some q → u.pt.isSome → ∃ i π' x, π = st i :: π' ∧ xs[i]? = some x ∧ x.1.way P.D π' = some u ∧ x.2.at π' = some q) :
    Src P (Fr xs R) m G Mine [(t, w)] spread := by
  refine ⟨?_, ?_⟩
  · intro i x π u q a b c e
    cases i <;> simp at a; subst a
    obtain ⟨i, π', x, rfl, a1, a2, a3⟩ := h π u q b c e
    simp only [spread, hs]; exact ⟨I.at_occ a1 a2 a3 e, .inl trivial⟩
  · intro i x π u q i' x' π' u' q' a b c e a' b' c' e' _ n
    cases i <;> simp at a; subst a
    cases i' <;> simp at a'; subst a'
    obtain ⟨i, π1, x, rfl, _⟩ := h π u q b c e
    obtain ⟨i', π2, x', rfl, _⟩ := h π' u' q' b' c' e'
    simp only [spread, hs]
    intro z; simp at z; rcases n with n | n
    · exact n rfl
    · exact n (by rw [z.1, z.2])

theorem Inv.one (I : Inv P d (Fr ((t, v) :: xs) R) m G) : Src P (Fr ((t, v) :: xs) R) m G Mine [(t, v)] (fun i π => .var (.inl i) π) where
  occ := by intro i x π u q a b c e; cases i <;> simp at a; subst a; exact ⟨I.at_occ (i := 0) rfl b c e, .inl trivial⟩
  inj := by
    intro i x π u q i' x' π' u' q' _ _ _ _ _ _ _ _ _ n e; simp at e; rcases n with n | n
    · exact n e.1
    · exact n e.2

/-- An arrow to an array, or to a part of one. -/
theorem Inv.span (hD : P.D.Fine) {a : V} {s : St} (I : Inv P d (Fr ((.ref b r (.arr t), a) :: xs) R) s.mem G) : ∃ c o n, a.span s = some (some (c, o, n)) ∧
    (∀ j, j < n → Inv P d (Fr [(.ref b r t, .ptr c [.elem (o + j)])] R) s.mem G) ∧
    (∀ x k, x + k ≤ n → Inv P d (Fr [(.ref b r (.arr t), .cut c (o + x) k)] R) s.mem G) := by
  have h := I.at_ty (i := 0) rfl
  have hu := h.2
  simp [T.upto] at hu
  have hh := I.here _ _ _ _ (I.at_occ (i := 0) (π := []) (q := a) rfl rfl (by simp [V.at]) rfl)
  have elem : ∀ {vs : List V} {k : Nat}, k < vs.length → ((V.arr vs).at [.elem k]).isSome := by
    intro vs k h; simp [V.at, nth_eq, h]
  rcases h.1.refd with ⟨c, p, rfl, lv, way, h1, h2⟩ | ⟨c, o, n, t', rfl, e, h1⟩
  · obtain ⟨w, v, _, hw, hh1, y, hv, _, hvt, _⟩ := I.leads
    obtain ⟨_, _, _, _, cl, _⟩ := I.cel c lv
    have := way_arr hD way cl; subst this
    simp [T.way] at way
    simp [V.at] at hv; subst hv
    obtain ⟨vs, rfl, he⟩ := hvt.elems
    refine ⟨c, 0, vs.length, by simp [V.span, St.at_look, y, V.at], fun j hj => ?_, fun x k hx => ?_⟩
    · refine I.narrow rfl rfl (.ref lv (by rw [way]; simp [T.way]) h1 h2) (by simp [T.upto, hu]) (fun c' π e => ⟨e.1, List.nil_prefix⟩) id (Nat.le_refl _) ?_
      simp only [Here, y]; exact elem (by omega)
    · refine I.narrow rfl rfl (.cut fun _ => ⟨lv, way, h1, h2⟩) (by simp [T.upto, hu]) (fun c' π e => ⟨e.1, List.nil_prefix⟩) id (Nat.le_refl _) ?_
      intro _; exact ⟨vs, by rw [y]; simp [V.at], by omega⟩
  · cases e
    refine ⟨c, o, n, rfl, fun j hj => ?_, fun x k hx => ?_⟩
    · obtain ⟨lv, way, h2, h3⟩ := h1 (by omega)
      obtain ⟨vs, z, l⟩ := hh (by omega)
      refine I.narrow rfl rfl (.ref lv (by rw [way]; simp [T.way]) h2 h3) (by simp [T.upto, hu]) (fun c' π e => ⟨e.1, o + j, by omega, by omega, e.2⟩) id (Nat.le_refl _) ?_
      obtain ⟨w, _, _, y⟩ := look_cel I lv
      rw [y] at z; simp [V.at] at z; subst z
      simp only [Here, y]; exact elem (by omega)
    · refine I.narrow rfl rfl (.cut fun hk => h1 (by omega)) (by simp [T.upto, hu]) ?_ id (Nat.le_refl _) ?_
      · rintro c' π ⟨e, i, a1, a2, a3⟩; exact ⟨e, i, by omega, by omega, a3⟩
      · intro hk; obtain ⟨vs, z, l⟩ := hh (by omega); exact ⟨vs, z, by omega⟩

/-- An arrow as several, each to a part of what it led to, no two of them to the same. -/
theorem Inv.fan {q : V} {L : List (T × V)} (I : Inv P d (Fr ((t, q) :: xs) R) m G) (e : t.pt.isSome)
    (h : ∀ (i : Nat) x, L[i]? = some x → (Has P G x.2 x.1 ∧ x.1.upto d = true) ∧ x.1.pt.isSome ∧ Sb x.2 q ∧ (x.1.uq = true → t.uq = true) ∧ t.life ≤ x.1.life ∧ Here m x.2)
    (n : ∀ (i j : Nat) x y, L[i]? = some x → L[j]? = some y → i ≠ j → ¬ Meet x.2 y.2) : Inv P d (Fr L R) m G := by
  have o0 : Occ P (Fr ((t, q) :: xs) R) m G (.var (.inl 0) []) q t none := .first (x := (t, q)) (by simp [T.way]) (by simp [V.at]) e
  have key : ∀ l p u k, Occ P (Fr L R) m G l p u k → (∃ (i : Nat) (x : T × V), l = .var (.inl i) [] ∧ L[i]? = some x ∧ p = x.2 ∧ u = x.1 ∧ k = none) ∨
      ((∀ (i : Nat) π, l ≠ .var (.inl i) π) ∧ Occ P (Fr ((t, q) :: xs) R) m G l p u k) := by
    intro l p u k o
    cases o with
    | @var i π _ _ _ s a a1 c1 e z =>
      cases i with
      | inl i =>
        obtain ⟨x, hx, rfl⟩ := sl_some a
        obtain ⟨rfl, rfl⟩ := atom (h i x hx).2.1 a1; cases atom_at c1
        exact .inl ⟨i, x, rfl, hx, rfl, rfl, by simp [z]⟩
      | inr i => exact .inr ⟨by simp, .var (s := s) a a1 c1 e z⟩
    | cell a a1 c1 e => exact .inr ⟨by simp, .cell a a1 c1 e⟩
  refine I.move (via fun _ _ => .var (.inl 0) []) ?_ I.cel (Nat.le_refl _) ?_ ?_ (fun _ _ _ a b => ⟨a, b⟩) ?_ (fun _ _ _ h => ⟨h, rfl, rfl, rfl⟩) ?_
  · rintro (i | i) s a
    · obtain ⟨x, hx, rfl⟩ := sl_some a; exact (h i x hx).1
    · exact I.ty (.inr i) s a
  · intro l p u k o
    rcases key _ _ _ _ o with ⟨i, x, rfl, hx, rfl, rfl, rfl⟩ | ⟨n, o⟩
    · exact ⟨_, _, o0, (h i x hx).2.2.1, (h i x hx).2.2.2.1, (h i x hx).2.2.2.2.1, by simp⟩
    · rw [via_ne n]; exact ⟨p, u, o, .refl, id, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  · intro l p u k l' p' u' k' o o' ne _ M
    rcases key _ _ _ _ o with ⟨i, x, rfl, hx, rfl, rfl, rfl⟩ | ⟨n1, o1⟩ <;> rcases key _ _ _ _ o' with ⟨j, y, rfl, hy, rfl, rfl, rfl⟩ | ⟨n2, o2⟩
    · exact (n i j x y hx hy (by rintro rfl; exact ne rfl) M).elim
    · rw [via_ne n2]; exact fun e => n2 _ _ e.symm
    · rw [via_ne n1]; exact fun e => n1 _ _ e
    · rw [via_ne n1, via_ne n2]; exact ne
  · intro l p u k o
    rcases key _ _ _ _ o with ⟨i, x, rfl, hx, rfl, rfl, rfl⟩ | ⟨_, o⟩
    · exact (h i x hx).2.2.2.2.2
    · exact I.here _ _ _ _ o
  · intro l p u k c1 π1 o _ E _
    rcases key _ _ _ _ o with ⟨i, x, rfl, hx, rfl, rfl, rfl⟩ | ⟨n, o⟩
    · simp [via] at E
    · rw [via_ne n] at E; exact E

/-- An array in two parts. -/
theorem Inv.halves (hD : P.D.Fine) {a : V} {s : St} (I : Inv P d (Fr ((.ref b r (.arr t), a) :: xs) R) s.mem G) : ∃ c o n, a.span s = some (some (c, o, n)) ∧
    ∀ k, k ≤ n → Inv P d (Fr [(.ref b r (.arr t), .cut c o k), (.ref b r (.arr t), .cut c (o + k) (n - k))] R) s.mem G := by
  obtain ⟨c, o, n, e, _, h2⟩ := I.span hD
  refine ⟨c, o, n, e, fun k hk => ?_⟩
  have J1 := h2 0 k (by omega)
  have J2 := h2 k (n - k) (by omega)
  have sb : ∀ x m, x + m ≤ n → Sb (.cut c (o + x) m) a := by
    rintro x m hx c' π ⟨rfl, i, i1, i2, i3⟩
    cases a with
    | ptr c1 p =>
      cases p with
      | nil => simp only [V.span] at e; split at e <;> simp at e; exact ⟨e.1, List.nil_prefix⟩
      | cons => simp [V.span] at e
    | cut c1 o1 n1 => simp [V.span] at e; obtain ⟨rfl, rfl, rfl⟩ := e; exact ⟨rfl, i, by omega, by omega, i3⟩
    | _ => simp [V.span] at e
  have one : ∀ {q : V}, Inv P d (Fr [(.ref b r (.arr t), q)] R) s.mem G → q.isPtr = true → Here s.mem q := fun J _ =>
    J.here _ _ _ _ (J.at_occ (i := 0) (π := []) rfl rfl (by simp [V.at]) rfl)
  refine I.fan rfl ?_ ?_
  · intro i x hx
    match i with
    | 0 => simp at hx; subst hx; exact ⟨by simpa using J1.at_ty (i := 0) rfl, rfl, by simpa using sb 0 k (by omega), id, Nat.le_refl _, by simpa using one J1 rfl⟩
    | 1 => simp at hx; subst hx; exact ⟨J2.at_ty (i := 0) rfl, rfl, sb k (n - k) (by omega), id, Nat.le_refl _, one J2 rfl⟩
    | i + 2 => simp at hx
  · have ne : ¬ Meet (.cut c o k) (.cut c (o + k) (n - k)) := by
      rintro ⟨c', π, ⟨_, i, a1, a2, a3⟩, _, j, b1, b2, b3⟩
      have := List.prefix_of_prefix_length_le a3 b3 (by simp)
      have := List.IsPrefix.eq_of_length this (by simp)
      simp at this; omega
    intro i j x y hx hy hn
    match i, j with
    | 0, 0 | 1, 1 => exact (hn rfl).elim
    | 0, 1 => simp at hx hy; subst hx; subst hy; exact ne
    | 1, 0 => simp at hx hy; subst hx; subst hy; exact fun h => ne h.symm
    | i + 2, _ => simp at hx
    | _, j + 2 => simp at hy

theorem St.put_eq {s : St} (h : s.mem[c]? = some ⟨some w, r, t⟩) (e : w.put p x = some w') : s.put c p x = some { s with mem := s.mem.set c ⟨some w', r, t⟩ } := by
  simp [St.put, h, e]

/-- The parts of the first value, then the others. -/
theorem Inv.pieces {t : T} {v : V} (I : Inv P d (Fr ((t, v) :: xs) R) m G) (ys : List (T × V)) (st : Nat → Step) (hs : ∀ i j, st i = st j → i = j)
    (hy : ∀ (i : Nat) y, ys[i]? = some y → Has P G y.2 y.1 ∧ y.1.upto d = true ∧
      ∀ π u q, y.1.way P.D π = some u → y.2.at π = some q → t.way P.D (st i :: π) = some u ∧ v.at (st i :: π) = some q) : Inv P d (Fr (ys ++ xs) R) m G := by
  have get : ∀ (i : Nat) (x : T × V), (ys ++ xs)[i]? = some x → (i < ys.length ∧ ys[i]? = some x) ∨ (¬ i < ys.length ∧ ((t, v) :: xs)[i - ys.length + 1]? = some x) := by
    intro i x e
    by_cases hi : i < ys.length
    · rw [List.getElem?_append_left hi] at e; exact .inl ⟨hi, e⟩
    · rw [List.getElem?_append_right (by omega)] at e; exact .inr ⟨hi, by simpa using e⟩
  refine I.build (f := fun i π => if i < ys.length then .var (.inl 0) (st i :: π) else .var (.inl (i - ys.length + 1)) π) ⟨?_, ?_⟩ ?_
  · intro i x π u q a b c e
    rcases get i x a with ⟨hi, a⟩ | ⟨hi, a⟩
    · obtain ⟨_, _, z⟩ := hy i x a
      obtain ⟨z1, z2⟩ := z π u q b c
      simp only [hi, ite_true]; exact ⟨I.at_occ (i := 0) rfl z1 z2 e, .inl trivial⟩
    · simp only [hi, ite_false]; exact ⟨I.at_occ a b c e, .inl trivial⟩
  · intro i x π u q i' x' π' u' q' _ _ _ _ _ _ _ _ _ n
    by_cases hi : i < ys.length <;> by_cases hj : i' < ys.length <;> simp only [hi, hj, ite_true, ite_false, ne_eq, Loc.var.injEq, Sum.inl.injEq, List.cons.injEq, true_and]
    · rintro ⟨z1, z2⟩; rcases n with n | n
      · exact n (hs _ _ z1)
      · exact n z2
    · rintro ⟨z1, _⟩; omega
    · rintro ⟨z1, _⟩; omega
    · rintro ⟨z1, z2⟩; rcases n with n | n
      · omega
      · exact n z2
  · intro i x a
    rcases get i x a with ⟨hi, a⟩ | ⟨hi, a⟩
    · exact ⟨(hy i x a).1, (hy i x a).2.1⟩
    · exact I.at_ty a

/-- All that values own is freed. -/
theorem freeAll_ok : ∀ {n xs} {s : St} {G r}, Inv P d (Fr xs R) s.mem G → freeAll P.D n xs s = some r →
    r.1 = .ok .unit ∧ r.2.did = s.did ∧ ∃ G', Inv P d (Fr [] R) r.2.mem G'
  | 0, _, _, _, _, _, h => by simp [freeAll] at h
  | n + 1, [], s, G, r, I, h => by simp [freeAll] at h; subst h; exact ⟨rfl, rfl, G, I⟩
  | n + 1, (t, v) :: xs, s, G, r, I, h => by
    have hty := I.at_ty (i := 0) rfl
    have parts := I.pieces
    have skip : Inv P d (Fr xs R) s.mem G := parts [] .elem (by simp) (by simp)
    cases t with
    | own t =>
      obtain ⟨c, rfl, _⟩ := hty.1.owned
      obtain ⟨w, z, J⟩ := I.take
      simp only [freeAll, St.at_look, z] at h
      exact freeAll_ok (s := s.free c) J h
    | arr t =>
      obtain ⟨vs, rfl, he⟩ := hty.1.elems
      simp only [freeAll] at h
      refine freeAll_ok (parts _ .elem (by simp) ?_) h
      intro i y a
      simp only [List.getElem?_map, Option.map_eq_some_iff] at a
      obtain ⟨w, a, rfl⟩ := a
      exact ⟨he i w a, by simpa [T.upto] using hty.2, fun π u q b c => ⟨by simpa [T.way] using b, by simp [V.at, nth_eq, a, c]⟩⟩
    | data k rs =>
      obtain ⟨g, vs, ts, rfl, hp, hl, he⟩ := hty.1.made
      simp only [freeAll, hp] at h
      refine freeAll_ok (parts _ (.part g) (by simp) ?_) h
      intro i y a
      obtain ⟨a1, a2⟩ := List.getElem?_zip_eq_some.1 a
      have w : T.way P.D (.data k rs) [.part g i] = some y.1 := by simp [T.way, hp, a1]
      exact ⟨he i _ _ a2 a1, way_upto w hty.2, fun π u q b c => ⟨by simp [T.way, hp, a1, b], by simp [V.at, nth_eq, a2, c]⟩⟩
    | _ => simp only [freeAll] at h; exact freeAll_ok skip h

/-! ### Every step -/

/-- The step did what was said: its value beside the variables that are left. -/
def Did (P : Prog) (d : Nat) (θ : List Nat) (ρ : List V) (K : κ → Option Sl) (s : St) (t : T) (Γ : Env) (r : Res × St) : Prop :=
  r.2.did = s.did ∧ ∃ G, match r.1 with
    | .ok v => Inv P d (Fr [(t.sub θ, v)] (Fm θ Γ ρ K)) r.2.mem G
    | .stop | .out => True
    | _ => False
variable {s : St} {t : T}
theorem Did.stop : Did P d θ ρ K s t Γ (.stop, s) := ⟨rfl, ⟨fun _ => .unit, fun _ => False, fun _ => 0, fun _ _ => none⟩, trivial⟩
theorem Did.same {v : V} (I : Inv P d (Fr [(t.sub θ, v)] (Fm θ Γ ρ K)) s.mem G) : Did P d θ ρ K s t Γ (.ok v, s) := ⟨rfl, G, I⟩
theorem Did.flat {v : V} (I : Inv P d (Fr xs (Fm θ Γ ρ K)) s.mem G) (f : t.flat = true) (h : Has P G v t) : Did P d θ ρ K s t Γ (.ok v, s) := by
  have e : t.sub θ = t := by cases t <;> first | rfl | simp [T.flat] at f
  refine .same (G := G) ?_
  rw [e]; exact I.plain (flat_bare f) h (by cases t <;> first | rfl | simp [T.flat] at f)

theorem pick2 (h : pick ρ [i, j] = some vs) : ∃ a b, ρ[i]? = some a ∧ ρ[j]? = some b ∧ vs = [a, b] := by
  simp only [pick] at h
  cases a : ρ[i]? <;> cases b : ρ[j]? <;> simp [a, b] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩
theorem pick3 (h : pick ρ [i, j, k] = some vs) : ∃ a b c, ρ[i]? = some a ∧ ρ[j]? = some b ∧ ρ[k]? = some c ∧ vs = [a, b, c] := by
  simp only [pick] at h
  cases a : ρ[i]? <;> cases b : ρ[j]? <;> cases c : ρ[k]? <;> simp [a, b, c] at h
  exact ⟨_, _, _, rfl, rfl, rfl, h.symm⟩

/-- The value a new array is filled with, beside; no unique arrow is in it. -/
theorem fill_ok (hD : P.D.Fine) {x : At} (hx : Rel x θ d) (I : Inv P d (Fr xs (Fm θ Γ ρ K)) m G) (hl : ρ.length = Γ.length) {y : Fill} (h : y.ty P.D x Γ = some t) :
    ∃ v, y.val ρ = some v ∧ Inv P d (Fr (xs ++ [(t.sub θ, v)]) (Fm θ Γ ρ K)) m G ∧ t.sized = true ∧
      ∀ π u, (t.sub θ).way P.D π = some u → (v.at π).isSome → u.pt.isSome → u.uq = false := by
  cases y with
  | var j =>
    simp only [Fill.ty] at h
    split at h
    · next t' e =>
      split at h <;> simp at h
      next c =>
        subst h; simp at c
        obtain ⟨v, a, J⟩ := use_ok (keep := 0) hD I hl (t := t') (Γ' := Γ) (j := j) (by simp [use, e, c.1])
        exact ⟨v, a, J, c.2, fun π u w _ _ => T.copy_uq (way_copy hD w (by simpa using c.1))⟩
    · simp at h
  | tag k rs g =>
    simp only [Fill.ty] at h
    split at h <;> simp at h
    next c =>
      subst h; simp at c
      have hp : P.D.parts k (rs.map (rg θ)) g = some [] := by rw [parts_sub, c.1]; rfl
      have none : ∀ π u q, (T.sub θ (.data k rs)).way P.D π = some u → (V.data g []).at π = some q → u.pt.isSome → False := by
        intro π u q a b e
        cases π with
        | nil => simp [T.sub, T.way] at a; subst a; simp [T.pt] at e
        | cons s π => cases s <;> simp [V.at, nth_eq] at b
      refine ⟨_, rfl, I.also none ?_ (T.sub_upto hx.le _), rfl, fun π u a b e => ?_⟩
      · exact .data hp rfl (by simp)
      · obtain ⟨q, b⟩ := Option.isSome_iff_exists.1 b; exact (none π u q a b e).elim

set_option maxHeartbeats 1600000 in
/-- What can be written with operands is nothing that is to stay as it is. -/
theorem Inv.write {ts : List T} {vs : List V} (I : Inv P d (Fr ((ts.map (T.sub θ)).zip vs) R) m G) (h : Write P m ts vs c π) : ¬ Fz.Z c π := by
  have uq_sub : ∀ {u : T}, (u.sub θ).uq = u.uq := by intro u; cases u <;> rfl
  have : ∃ l p t, Occ P (Fr ((ts.map (T.sub θ)).zip vs) R) m G l p t none ∧ t.uq = true ∧ Cov p c π ∧ ¬ Fz.Z c π := by
    induction h with
    | @var t v π0 u p c π i a b w e f g =>
      have o : Occ P (Fr ((ts.map (T.sub θ)).zip vs) R) m G (.var (.inl i) π0) p (u.sub θ) none := by
        refine .var (s := ⟨v, t.sub θ, none⟩) ?_ (way_sub w) f ?_ (by simp)
        · have : ((ts.map (T.sub θ)).zip vs)[i]? = some (t.sub θ, v) := List.getElem?_zip_eq_some.2 ⟨by simp [a], b⟩
          simp only [Sum.elim_inl, sl, this]; rfl
        · cases u <;> simp_all [T.uq, T.pt, T.sub]
      exact ⟨_, _, _, o, uq_sub.trans e, g, I.clear o (uq_sub.trans e) g⟩
    | @cell π' u p c π c' k _ a w e f g ih =>
      obtain ⟨l, q, t, o, h1, h2, h3⟩ := ih
      have lv := ((o.has I).tgt o.pt (o.upto I) h2.to).1
      obtain ⟨v, b, _⟩ := I.cel _ lv
      rw [a] at b; cases b
      have o' := Occ.cell (P := P) (S := Fr ((ts.map (T.sub θ)).zip vs) R) lv w f (by cases u <;> simp_all [T.uq, T.pt])
      rw [I.unlent o h1 h2] at o'
      refine ⟨_, _, _, o', e, g, fun z => ?_⟩
      rcases I.away _ _ _ _ _ _ o' e g z with ⟨_, _, e1, z'⟩ | ⟨_, _, e1, _⟩
      · cases e1; exact h3 z'
      · simp at e1
  obtain ⟨_, _, _, _, _, _, h⟩ := this; exact h

theorem leaf_ok {W : World} (hW : W.Good P) (hc : W.Calm P) (hD : P.D.Fine) {x : At} (hx : Rel x θ d) (I : Inv P d (Fm θ Γ ρ K) s.mem G) (hl : ρ.length = Γ.length)
    {l : Leaf} (h : inferLeaf P x keep Γ l = some (t, Γ')) : Did P d θ ρ K s t Γ' (leaf P W θ n ρ s l) := by
  have I0 := I.ops
  have sub1 : ∀ {j t Δ}, use P.D keep Γ j = some (t, Δ) → ∃ v, ρ[j]? = some v ∧ Inv P d (Fr [(t.sub θ, v)] (Fm θ Δ ρ K)) s.mem G := fun h => use_ok hD I0 hl h
  have subs : ∀ {js ts Δ}, uses P.D keep Γ js = some (ts, Δ) → ∃ vs, pick ρ js = some vs ∧ vs.length = ts.length ∧
    Inv P d (Fr ((ts.map (T.sub θ)).zip vs) (Fm θ Δ ρ K)) s.mem G := fun h => by simpa using uses_ok hD I0 hl h
  have two : ∀ {i j a b Δ}, uses P.D keep Γ [i, j] = some ([a, b], Δ) → ∃ v w, ρ[i]? = some v ∧ ρ[j]? = some w ∧
      Inv P d (Fr [(a.sub θ, v), (b.sub θ, w)] (Fm θ Δ ρ K)) s.mem G := by
    intro i j a b Δ h
    obtain ⟨vs, p, _, J⟩ := subs h
    obtain ⟨v, w, h1, h2, rfl⟩ := pick2 p
    exact ⟨v, w, h1, h2, J⟩
  cases l with
  | var i =>
    obtain ⟨v, a, J⟩ := sub1 h
    simp only [leaf, a]; exact .same J
  | lit w g n => simp only [inferLeaf] at h; split at h <;> simp at h; obtain ⟨rfl, rfl⟩ := h; exact .flat I0 rfl (.int (by assumption))
  | bit b => simp [inferLeaf] at h; obtain ⟨rfl, rfl⟩ := h; exact .flat I0 rfl .bit
  | unit => simp [inferLeaf] at h; obtain ⟨rfl, rfl⟩ := h; exact .flat I0 rfl .unit
  | fn f k =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next a b h1 h2 => obtain ⟨h3, rfl, rfl⟩ := h; exact .flat I0 rfl (.fn h1 (h3 ▸ h2))
  | ar o w g i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨v, w, a, b, J⟩ := two h1
      obtain ⟨x, rfl, _⟩ := (J.at_ty (i := 0) rfl).1.num
      obtain ⟨y, rfl, _⟩ := (J.at_ty (i := 1) rfl).1.num
      simp only [leaf, a, b]
      split
      · next e => exact .flat J rfl (.int (arith_in e))
      · exact .stop
  | cmp o w g i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨v, w, a, b, J⟩ := two h1
      obtain ⟨x, rfl, _⟩ := (J.at_ty (i := 0) rfl).1.num
      obtain ⟨y, rfl, _⟩ := (J.at_ty (i := 1) rfl).1.num
      simp only [leaf, a, b]; exact .flat J rfl .bit
  | eqb o i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨v, w, a, b, J⟩ := two h1
      obtain ⟨x, rfl⟩ := (J.at_ty (i := 0) rfl).1.bool
      obtain ⟨y, rfl⟩ := (J.at_ty (i := 1) rfl).1.bool
      simp only [leaf, a, b]; exact .flat J rfl .bit
  | cast chk w g w' g' i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨v, a, J⟩ := sub1 h1
      obtain ⟨x, rfl, _⟩ := (J.at_ty (i := 0) rfl).1.num
      simp only [leaf, a]
      split
      · split
        · exact .flat J rfl (.int (by assumption))
        · exact .stop
      · exact .flat J rfl (.int (wrap_in ..))
  | b2n w g i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨v, a, J⟩ := sub1 h1
      obtain ⟨x, rfl⟩ := (J.at_ty (i := 0) rfl).1.bool
      simp only [leaf, a]; exact .flat J rfl (.int (wrap_in ..))
  | prim k js t' =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next ts Δ h1 =>
      obtain ⟨⟨⟨h2, h3⟩, h4⟩, rfl, rfl⟩ := h
      obtain ⟨vs, a, hl', J⟩ := subs h1
      simp only [leaf, a]
      split
      · next v m' e =>
        obtain ⟨g1, g2, g3⟩ := hW _ _ _ _ _ _ _ _ h2 hl' e
        have J := J.world g1 g2 (hc _ _ _ _ _ _ _ _ h2 hl' e fun c π z => J.write z)
        split
        · next r u hf =>
          obtain ⟨b, rfl⟩ : ∃ b, t' = .ref b r u := by
            cases t' <;> simp [T.fresh] at hf; obtain ⟨rfl, rfl⟩ := hf; exact ⟨_, rfl⟩
          simp [T.fresh] at h4
          simp only [T.fresh] at g3
          obtain ⟨p1, p2⟩ := g3 G θ
          simp [T.upto] at h3
          obtain ⟨G', J⟩ := J.new (r := rg θ r) (t' := .ref b (rg θ r) (u.sub θ)) (bare_src p2) p1 (T.sub_upto hx.le _) (by simpa using h4.2) (rg_le hx.le _)
            (.inr ⟨rfl, by rw [T.sub_zero h4.1]; exact T.upto_mono h4.1 (Nat.zero_le _)⟩)
          exact ⟨rfl, G', J⟩
        · next hf =>
          simp only [hf] at g3
          obtain ⟨p1, p2⟩ := g3 G θ
          exact ⟨rfl, G, J.plain p2 p1 (T.sub_upto hx.le _)⟩
      · exact .stop
  | mk k rs g js =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next ps ts Δ h0 h1 =>
      obtain ⟨⟨rfl, _⟩, rfl, rfl⟩ := h
      obtain ⟨vs, a, hl', J⟩ := subs h1
      simp only [leaf, a]
      have hp : P.D.parts k (rs.map (rg θ)) g = some (ps.map (T.sub θ)) := by rw [parts_sub, h0]; rfl
      refine .same (G := G) (J.build (J.all (.part g) (fun _ => rfl) ?_) ?_)
      · intro π u q b c e
        cases π with
        | nil => simp [T.sub, T.way] at b; subst b; simp [T.pt] at e
        | cons s π =>
          cases s with
          | elem => simp [T.sub, T.way] at b
          | part g' i =>
            simp only [V.at, nth_eq] at c
            split at c
            · next e =>
              subst e
              simp only [T.sub, T.way, hp, Option.bind_some] at b
              obtain ⟨w, c1, c2⟩ := Option.bind_eq_some_iff.1 c
              split at b
              · next t1 e1 => exact ⟨i, π, (t1, w), rfl, List.getElem?_zip_eq_some.2 ⟨e1, c1⟩, b, c2⟩
              · simp at b
            · simp at c
      · intro i y e; cases i <;> simp at e; subst e
        exact ⟨.data hp (by simp [hl']) fun i v t b c => (J.at_ty (List.getElem?_zip_eq_some.2 ⟨c, b⟩)).1, T.sub_upto hx.le _⟩
  | weak u r i =>
    simp only [inferLeaf] at h
    split at h
    · next v a t1 Δ h1 =>
      split at h <;> simp at h
      next c =>
        obtain ⟨rfl, rfl⟩ := h
        simp at c
        obtain ⟨w, a, J⟩ := sub1 h1
        simp only [leaf, a]
        have o := hx.over c.2
        have ty := J.at_ty (i := 0) rfl
        refine .same (G := G) (J.narrow rfl rfl ?_ (T.sub_upto hx.le _) .refl ?_ ?_ (J.here _ _ _ _ (J.at_occ (i := 0) (π := []) (q := w) rfl rfl (by simp [V.at]) rfl)))
        · rcases ty.1.refd with ⟨_, _, rfl, a1, a2, a3, a4⟩ | ⟨_, _, _, t2, rfl, e, a1⟩
          · exact .ref a1 a2 (Nat.le_trans a3 o) (T.upto_mono a4 o)
          · simp only [T.sub, e]; exact .cut fun h => by obtain ⟨a1, a2, a3, a4⟩ := a1 h; exact ⟨a1, a2, Nat.le_trans a3 o, T.upto_mono a4 o⟩
        · simp [T.sub, T.uq, T.pt]; rcases c.1 with c | c <;> simp [c]
        · simp [T.sub, T.life]; exact o
    · simp at h
  | new q r t' i =>
    simp only [inferLeaf] at h
    split at h
    · next u Δ h1 =>
      split at h
      · simp at h
      · next c =>
        simp at c; obtain ⟨c1, rfl⟩ := c
        obtain ⟨w, a, J⟩ := sub1 h1
        have ty := J.at_ty (i := 0) rfl
        have cl : (t'.sub θ).cell = true := by rw [T.cell_sub]; cases t' <;> simp_all [T.cell, T.sized]
        simp only [leaf, a]
        split at h
        · next r =>
          split at h <;> simp at h
          next c =>
            simp at c; obtain ⟨rfl, rfl⟩ := h
            obtain ⟨G', J⟩ := J.new (r := rg θ r) J.one ty.1 ty.2 cl (rg_le hx.le _) (.inr ⟨rfl, hx.overT c.1⟩)
            exact ⟨rfl, G', J⟩
        · simp at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨G', J⟩ := J.new (r := 0) (b := true) J.one ty.1 ty.2 cl (Nat.zero_le _) (.inl ⟨rfl, rfl⟩)
          exact ⟨rfl, G', J⟩
    · simp at h
  | newArr q r t' i y =>
    simp only [inferLeaf] at h
    split at h
    · next Δ u h1 =>
      split at h
      · simp at h
      · next c =>
        simp at c
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
        obtain ⟨⟨_, Δ1⟩, h1, _, h2, e1, e2, e3⟩ := h1
        simp only at e1 e2 h2
        subst e1 e2 e3 c
        obtain ⟨w, a, J⟩ := sub1 h1
        obtain ⟨x, rfl, _⟩ := (J.at_ty (i := 0) rfl).1.num
        obtain ⟨v, b, J, sz, dup⟩ := fill_ok hD hx J (by rw [(use_same h1).1]; exact hl) h2
        have ty := J.at_ty (i := 1) rfl
        simp only [leaf, a, b]
        have ha : Has P G (.arr (List.replicate x.toNat v)) (.arr (t'.sub θ)) := .arr fun i w e => by
          rw [List.getElem?_replicate] at e; split at e <;> simp at e; subst e; exact ty.1
        have hs : Src P (Fr [(T.sub θ (.num 64 false), V.int x), (t'.sub θ, v)] (Fm θ Δ1 ρ K)) s.mem G Mine [(.arr (t'.sub θ), .arr (List.replicate x.toNat v))]
            (fun _ π => .var (.inl 1) (π.drop 1)) := by
          have get : ∀ π u q, (T.arr (t'.sub θ)).way P.D π = some u → (V.arr (List.replicate x.toNat v)).at π = some q → u.pt.isSome →
              (t'.sub θ).way P.D (π.drop 1) = some u ∧ v.at (π.drop 1) = some q := by
            intro π u q b c e
            cases π with
            | nil => simp [T.way] at b; subst b; simp [T.pt] at e
            | cons s π =>
              cases s with
              | part => simp [T.way] at b
              | elem i =>
                simp only [V.at, nth_eq, List.getElem?_replicate] at c
                split at c
                · exact ⟨by simpa [T.way] using b, by simpa using c⟩
                · simp at c
          refine ⟨?_, ?_⟩
          · intro i x π u q a b c e
            cases i <;> simp at a; subst a
            obtain ⟨b, c⟩ := get π u q b c e
            exact ⟨J.at_occ (i := 1) rfl b c e, .inl trivial⟩
          · intro i x π u q _ _ _ _ _ a b c e _ _ _ _ hu
            cases i <;> simp at a; subst a
            obtain ⟨b, c⟩ := get π u q b c e
            have z := dup (π.drop 1) u b (by rw [c]; rfl) e
            rw [z] at hu; simp at hu
        split at h
        · next r =>
          split at h <;> simp at h
          next c =>
            simp at c; obtain ⟨rfl, rfl⟩ := h
            obtain ⟨G', J⟩ := J.new (r := rg θ r) hs ha ty.2 (by simpa [T.cell] using sz) (rg_le hx.le _) (.inr ⟨rfl, hx.overT c.1⟩)
            exact ⟨rfl, G', J⟩
        · simp at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨G', J⟩ := J.new (r := 0) (b := true) hs ha ty.2 (by simpa [T.cell] using sz) (Nat.zero_le _) (.inl ⟨rfl, rfl⟩)
          exact ⟨rfl, G', J⟩
    · simp at h
  | arrOf r t' js =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next ts Δ h1 =>
      obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, rfl, rfl⟩ := h
      obtain ⟨vs, a, hl', J⟩ := subs h1
      simp only [leaf, a]
      have look : ∀ (i : Nat) w, vs[i]? = some w → ((ts.map (T.sub θ)).zip vs)[i]? = some (t'.sub θ, w) := by
        intro i w e
        have hi : i < ts.length := by rw [← hl']; exact (List.getElem?_eq_some_iff.1 e).1
        refine List.getElem?_zip_eq_some.2 ⟨?_, e⟩
        rw [List.getElem?_map, List.getElem?_eq_getElem hi, c2 _ (List.getElem_mem hi)]; rfl
      have hs := J.all (t := .arr (t'.sub θ)) (w := .arr vs) .elem (fun _ => rfl) (by
        intro π u q b c e
        cases π with
        | nil => simp [T.way] at b; subst b; simp [T.pt] at e
        | cons s π =>
          cases s with
          | part => simp [T.way] at b
          | elem i =>
            simp only [V.at, nth_eq] at c
            obtain ⟨w, x1, x2⟩ := Option.bind_eq_some_iff.1 c
            exact ⟨i, π, _, rfl, look i w x1, by simpa [T.way] using b, x2⟩)
      obtain ⟨G', J⟩ := J.new (r := rg θ r) hs (.arr fun i w e => (J.at_ty (look i w e)).1) (T.sub_upto (t := .arr t') hx.le) (by simpa [T.cell] using c1) (rg_le hx.le _)
        (.inr ⟨rfl, hx.overT (t := .arr t') c3⟩)
      exact ⟨rfl, G', J⟩
  | str bs =>
    simp [inferLeaf] at h; obtain ⟨rfl, rfl⟩ := h
    have b : Bare P (.arr (.num 8 false)) (.arr (bs.map fun b => .int b.toNat)) := by
      intro π u q b _ e
      cases π with
      | nil => simp [T.way] at b; subst b; simp [T.pt] at e
      | cons s π =>
        cases s with
        | part => simp [T.way] at b
        | elem i => simp [flat_way (t := .num 8 false) rfl (by simpa [T.way] using b)] at e
    obtain ⟨G', J⟩ := I0.new (r := 0) (t' := .ref false 0 (.arr (.num 8 false))) (bare_src b) (.arr fun i v e => by
      simp only [List.getElem?_map, Option.map_eq_some_iff] at e
      obtain ⟨b, _, rfl⟩ := e
      have := b.toNat_lt
      exact .int (by simp [inRange]; omega)) rfl rfl (Nat.zero_le _) (.inr ⟨rfl, rfl⟩)
    exact ⟨rfl, G', J⟩
  | load i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨⟨c1, c2⟩, rfl, rfl⟩ := h
      obtain ⟨v, a, J⟩ := sub1 h1
      rcases (J.at_ty (i := 0) rfl).1.refd with ⟨c, p, rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
      · obtain ⟨v, b, J⟩ := J.load hD (by simpa using c1)
        simp only [leaf, a, St.at_look, b]; exact .same J
      · rw [← T.sized_sub (θ := θ), e] at c2; simp [T.sized] at c2
  | store i j =>
    simp only [inferLeaf] at h
    split at h
    · next h1 =>
      split at h <;> simp at h
      next c =>
        simp at c; obtain ⟨rfl, c2⟩ := c; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨v, w, a, b, J⟩ := two h1
        rcases (J.at_ty (i := 0) rfl).1.refd with ⟨c, p, rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
        · obtain ⟨o, w0, w', h1, h2, h3, J⟩ := J.swap
          simp only [leaf, a, b, St.put_eq h2 h3]
          exact ⟨rfl, _, J.plain (flat_bare (t := .unit) rfl) .unit rfl⟩
        · rw [← T.sized_sub (θ := θ), e] at c2; simp [T.sized] at c2
    · simp at h
  | swap i j =>
    simp only [inferLeaf] at h
    split at h
    · next h1 =>
      split at h <;> simp at h
      next c =>
        simp at c; obtain ⟨rfl, c2⟩ := c; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨v, w, a, b, J⟩ := two h1
        rcases (J.at_ty (i := 0) rfl).1.refd with ⟨c, p, rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
        · obtain ⟨o, w0, w', h1, h2, h3, J⟩ := J.swap
          simp only [leaf, a, b, St.put_eq h2 h3, St.at_look, h1]
          exact ⟨rfl, _, J⟩
        · rw [← T.sized_sub (θ := θ), e] at c2; simp [T.sized] at c2
    · simp at h
  | field i f =>
    simp only [inferLeaf] at h
    split at h
    · next u r k rs Δ h1 =>
      split at h
      · next vs ts h2 h3 =>
        split at h
        · next t1 h4 =>
          split at h <;> simp at h
          next c =>
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨v, a, J⟩ := sub1 h1
            rcases (J.at_ty (i := 0) rfl).1.refd with ⟨c, p, rfl, lv, way, hh, up⟩ | ⟨_, _, _, _, _, e, _⟩
            · simp only [leaf, a]
              obtain ⟨w, v, _, _, _, y, hv, _, hvt, _⟩ := J.leads
              obtain ⟨g, us, ts', rfl, e1, e2, _⟩ := Has.made hvt
              have hp : P.D.parts k (rs.map (rg θ)) 0 = some (ts.map (T.sub θ)) := by rw [parts_sub, h3]; rfl
              have hg : g = 0 := by
                simp only [Decls.parts, Option.map_eq_some_iff, Option.bind_eq_some_iff] at e1
                obtain ⟨_, ⟨_, b1, b2⟩, _⟩ := e1
                rw [h2] at b1; cases b1
                have := (Array.getElem?_eq_some_iff.1 b2).1; omega
              subst hg
              rw [hp] at e1; cases e1
              have hw : T.way P.D (.data k (rs.map (rg θ))) [.part 0 f] = some (t1.sub θ) := by simp [T.way, hp, h4]
              refine .same (G := G) (J.narrow rfl rfl (.ref lv (by rw [way_append _ way]; exact hw) hh up) (T.sub_upto hx.le _)
                (fun c' π e => ⟨e.1, (List.prefix_append _ _).trans e.2⟩) id (Nat.le_refl _) ?_)
              have hf : f < us.length := by rw [e2]; simp; exact (List.getElem?_eq_some_iff.1 h4).1
              simp [Here, y, at_append, hv, V.at, nth_eq, hf]
            · simp [T.sub] at e
        · simp at h
      · simp at h
    · simp at h
  | «at» i j =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨v, w, a, b, J⟩ := two h1
      obtain ⟨x, rfl, _⟩ := (J.at_ty (i := 1) rfl).1.num
      obtain ⟨c, o, n, e, h2, _⟩ := J.span hD
      simp only [leaf, a, b, e]
      split
      · next h => exact .same (h2 _ h)
      · exact .stop
  | len i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨v, a, J⟩ := sub1 h1
      obtain ⟨c, o, n, e, h2, _⟩ := J.span hD
      simp only [leaf, a, e]
      split
      · exact .flat J rfl (.int (by assumption))
      · exact .stop
  | slice i j k =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨vs, p, _, J⟩ := subs h1
      obtain ⟨v, w, z, a, b, b', rfl⟩ := pick3 p
      obtain ⟨x, rfl, _⟩ := (J.at_ty (i := 1) rfl).1.num
      obtain ⟨y, rfl, _⟩ := (J.at_ty (i := 2) rfl).1.num
      obtain ⟨c, o, n, e, _, h2⟩ := J.span hD
      simp only [leaf, a, b, b', e]
      split
      · next h => exact .same (h2 _ _ h)
      · exact .stop
  | grow i j y =>
    simp only [inferLeaf] at h
    split at h
    · next r t1 Δ u h1 =>
      split at h <;> simp at h
      next c =>
        subst c; obtain ⟨rfl, rfl⟩ := h
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
        obtain ⟨⟨_, _⟩, h1, _, h2, rfl, rfl, rfl⟩ := h1
        obtain ⟨v, w, a, b, J⟩ := two h1
        obtain ⟨x, rfl, _⟩ := (J.at_ty (i := 1) rfl).1.num
        obtain ⟨z, b', J, sz, dup⟩ := fill_ok hD hx J (by rw [(uses_same h1).1]; exact hl) h2
        rcases (J.at_ty (i := 0) rfl).1.refd with ⟨c, p, rfl, lv, way, _⟩ | ⟨_, _, _, _, rfl, _⟩
        · obtain ⟨_, _, _, _, cl, _⟩ := J.cel c lv
          have := way_arr hD way cl; subst this
          obtain ⟨vs, h3, h4, _⟩ := J.grow (n := 0) dup
          obtain ⟨_, _, h5, J⟩ := J.grow (n := x.toNat - vs.length) dup
          rw [h4] at h5; simp at h5; subst h5
          simp only [leaf, a, b, b', St.at_look, h3, St.put_eq (p := []) h4 rfl]
          exact ⟨rfl, _, J.plain (flat_bare (t := .unit) rfl) .unit rfl⟩
        · simp only [leaf, a, b, b']; exact .stop
    · simp at h
  | through i =>
    have go : ∀ {u : Bool} {r : Nat} {t0 : T} {r1 : Nat} {t1 : T} {v : V} {Δ : Env}, ρ[i]? = some v → Inv P d (Fr [(.ref u (rg θ r) (t0.sub θ), v)] (Fm θ Δ ρ K)) s.mem G → t0.pt = some (true, r1, t1) →
        Did P d θ ρ K s (.ref u r t1) Δ (leaf P W θ n ρ s (.through i)) := by
      intro u r t0 r1 t1 v Δ a J hp
      have hp' := pt_sub (θ := θ) hp
      rcases (J.at_ty (i := 0) rfl).1.refd with ⟨c, p, rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
      · obtain ⟨_, q', _, _, _, y, hv, _, hvt, _⟩ := J.leads
        obtain ⟨q, G', h1, _, J⟩ := J.through hp'
        have hq := hvt.isPtr (by simp [hp'])
        rw [y, hv] at h1; cases h1
        cases q' <;> simp [V.isPtr] at hq <;> simp only [leaf, a, St.at_look, y, hv] <;> exact ⟨rfl, G', J⟩
      · rw [e] at hp'; simp [T.pt] at hp'
    simp only [inferLeaf] at h
    split at h <;> simp at h
    · next h1 => obtain ⟨rfl, rfl⟩ := h; obtain ⟨v, a, J⟩ := sub1 h1; exact go a J rfl
    · next h1 => obtain ⟨rfl, rfl⟩ := h; obtain ⟨v, a, J⟩ := sub1 h1; exact go a J rfl
  | unbox i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨_, rfl, rfl⟩ := h
      obtain ⟨v, a, J⟩ := sub1 h1
      obtain ⟨c, rfl, _⟩ := (J.at_ty (i := 0) rfl).1.owned
      obtain ⟨w, b, J⟩ := J.take
      simp only [leaf, a, St.at_look, b]; exact ⟨rfl, _, J⟩
  | renew t' i j y =>
    simp only [inferLeaf] at h
    split at h
    · next t1 Δ u h1 =>
      split at h <;> simp at h
      next c =>
        obtain ⟨e1, e2⟩ := c
        obtain ⟨e3, e4⟩ := h
        subst e1 e2 e3 e4
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
        obtain ⟨⟨_, Δ1⟩, h1, t', h2, e1, e2, e3⟩ := h1
        simp only at e1 e2 h2
        subst e1 e2 e3
        obtain ⟨v, w, a, b, J⟩ := two h1
        obtain ⟨x, rfl, _⟩ := (J.at_ty (i := 1) rfl).1.num
        obtain ⟨z, b', J, sz, dup⟩ := fill_ok hD hx J (by rw [(uses_same h1).1]; exact hl) h2
        obtain ⟨c, rfl, _⟩ := (J.at_ty (i := 0) rfl).1.owned
        obtain ⟨w', h3, J⟩ := J.take
        have ty := J.at_ty (i := 0) rfl
        obtain ⟨vs, rfl, he⟩ := ty.1.elems
        have hz := J.at_ty (i := 2) rfl
        simp only [leaf, a, b, b', St.at_look, h3]
        have elem : ∀ {i : Nat} {q : V} {π : List Step}, V.nth (vs ++ List.replicate (x.toNat - vs.length) z) i π = some q → (i < vs.length ∧ V.nth vs i π = some q) ∨ (¬ i < vs.length ∧ z.at π = some q) := by
          intro i q π h
          rw [nth_eq] at h ⊢
          by_cases e : i < vs.length
          · rw [List.getElem?_append_left e] at h; exact .inl ⟨e, h⟩
          · rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at h
            split at h
            · exact .inr ⟨e, h⟩
            · simp at h
        have hs := Src.mk (P := P) (S := Fr ([(T.sub θ (.arr t'), .arr vs), (T.sub θ (.num 64 false), .int x), (t'.sub θ, z)]) (Fm θ Δ1 ρ K)) (m := (s.mem.modify c fun k => { k with v := none })) (G := G.free c) (Z := Mine)
            (L := [(.arr (t'.sub θ), .arr (vs ++ List.replicate (x.toNat - vs.length) z))])
            (f := fun _ π => match π with | .elem i :: π => if i < vs.length then .var (.inl 0) (.elem i :: π) else .var (.inl 2) π | π => .var (.inl 0) π)
            (by
              intro i y π u q a b c e
              cases i <;> simp at a; subst a
              cases π with
              | nil => simp [T.way] at b; subst b; simp [T.pt] at e
              | cons s π =>
                cases s with
                | part => simp [T.way] at b
                | elem i =>
                  simp only [V.at] at c
                  rcases elem c with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · simp only [h1, ite_true]
                    exact ⟨J.at_occ (i := 0) (π := .elem i :: π) rfl (by simpa [T.way, T.sub] using b) (by simpa [V.at] using h2) e, .inl trivial⟩
                  · simp only [h1, ite_false]
                    exact ⟨J.at_occ (i := 2) rfl (by simpa [T.way] using b) h2 e, .inl trivial⟩)
            (by
              intro i y π u q i' y' π' u' q' a b c e a' b' c' e' hu n
              cases i <;> simp at a; subst a
              cases i' <;> simp at a'; subst a'
              cases π with
              | nil => simp [T.way] at b; subst b; simp [T.pt] at e
              | cons s π =>
                cases s with
                | part => simp [T.way] at b
                | elem i =>
                  cases π' with
                  | nil => simp [T.way] at b'; subst b'; simp [T.pt] at e'
                  | cons s' π' =>
                    cases s' with
                    | part => simp [T.way] at b'
                    | elem i' =>
                      simp only [V.at] at c
                      rcases elem c with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · simp only [h1, ite_true]; split
                        · simpa using n
                        · simp
                      · simp [dup π u (by simpa [T.way] using b) (by simp [h2]) e] at hu)
        obtain ⟨G', J⟩ := J.new (r := 0) (b := true) hs (.arr fun i v h => by
            by_cases e : i < vs.length
            · rw [List.getElem?_append_left e] at h; exact he i v h
            · rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at h
              split at h <;> simp at h
              subst h; exact hz.1) ty.2 (by simpa [T.cell] using sz) (Nat.zero_le _) (.inl ⟨rfl, rfl⟩)
        exact ⟨rfl, G', by simpa [St.free, St.new, T.sub] using J⟩
    · simp at h
  | drop t' i =>
    simp only [inferLeaf] at h
    split at h <;> simp at h
    next h1 =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨v, a, J⟩ := sub1 h1
      simp only [leaf, a]
      cases e : freeAll P.D n [(t'.sub θ, v)] s with
      | none => exact ⟨rfl, G, trivial⟩
      | some r =>
        obtain ⟨h1, h2, G', J⟩ := freeAll_ok J e
        refine ⟨h2, G', ?_⟩
        simp only [Option.getD_some, h1]
        exact J.plain (flat_bare (t := .unit) rfl) .unit rfl
end Ki.Own
