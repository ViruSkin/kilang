import Ki.Join.Steps
import Ki.Own.Mix
/-!
# What it is worth that two readings agree

`agree` lays a function of `Ki.Own` (what the program does with values and cells) beside its fellow of `Ki.Code.Low` (what the machine code does with words
and bytes). Here: if it says yes, the two go the same way (`agree_right`).
-/
namespace Ki.Join
open Ki.Own (T V Step E St Cell Leaf)
open Ki.Code (W Mem Stack ld st)

variable {Λ : Lays} {L L' : Map} {mem mem' : List Cell} {Z : Site} {d : Nat} {Γ : List Ds} {ρ : List V} {K : Kn} {env : List W} {m m' : Mem} {Q : List Code.Fun}

/-! ### Several values at once -/

def Encs (Λ : Lays) (L : Map) : List Sh → List V → List W → Prop
  | [], [], [] => True
  | t :: ts, v :: vs, w :: ws => (t.word = true ∧ Enc Λ L t v w) ∧ Encs Λ L ts vs ws
  | _, _, _ => False

theorem Encs.grow (g : Grow L L') : ∀ {ts : List Sh} {vs : List V} {ws : List W}, Encs Λ L ts vs ws → Encs Λ L' ts vs ws
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, h => ⟨⟨h.1.1, h.1.2.grow g⟩, Encs.grow g h.2⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem Encs.len : ∀ {ts : List Sh} {vs : List V} {ws : List W}, Encs Λ L ts vs ws → vs.length = ts.length ∧ ws.length = ts.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by have := Encs.len h.2; simp [this]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem Encs.get : ∀ {ts : List Sh} {vs : List V} {ws : List W}, Encs Λ L ts vs ws → ∀ {i : Nat} {t : Sh}, ts[i]? = some t → ∃ v w, vs[i]? = some v ∧ ws[i]? = some w ∧ t.word = true ∧ Enc Λ L t v w
  | [], _, _, _, i, t, h => by simp at h
  | _ :: _, _ :: _, _ :: _, H, 0, t, h => by simp at h; subst h; exact ⟨_, _, rfl, rfl, H.1.1, H.1.2⟩
  | _ :: _, _ :: _, _ :: _, H, i + 1, t, h => by simp at h; simpa using Encs.get H.2 h
  | _ :: _, [], _, h, _, _, _ | _ :: _, _ :: _, [], h, _, _, _ => h.elim

theorem Encs.canon : ∀ {ts : List Sh} {vs : List V} {ws : List W} {us : List IntTy}, Encs Λ L ts vs ws → ts.map Sh.ty = us.map some → Code.canons us ws = ws ∧ us.length = ts.length
  | [], [], [], us, _, h => by cases us <;> simp at h; simp [Code.canons]
  | t :: ts, _ :: _, w :: ws, us, H, h => by
    cases us with
    | nil => simp at h
    | cons u us =>
      simp at h
      obtain ⟨a, b⟩ := Encs.canon H.2 h.2
      refine ⟨?_, by simp [b]⟩
      show u.canon w :: Code.canons us ws = _
      rw [ty_canon h.1 H.1.2, a]
  | [], [], _ :: _, _, h, _ | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ | _ :: _, _ :: _, [], _, h, _ => h.elim

theorem canons_u64 : ∀ {x : Nat} {us : List IntTy} {ws : List W}, us.map some = List.replicate x (some u64) → ws.length = x → Code.canons us ws = ws
  | 0, us, [], h, _ => by cases us <;> simp at h; simp [Code.canons]
  | x + 1, us, w :: ws, h, l => by
    cases us with
    | nil => simp at h
    | cons u us =>
      simp only [List.map_cons, List.replicate_succ, List.cons.injEq, Option.some.injEq] at h
      show u.canon w :: Code.canons us ws = _
      rw [h.1, u64_canon, canons_u64 h.2 (by simpa using l)]
  | 0, _, _ :: _, _, l => by simp at l
  | _ + 1, _, [], _, l => by simp at l

theorem canons_append : ∀ {us vs : List IntTy} {a b : List W}, us.length = a.length → Code.canons (us ++ vs) (a ++ b) = Code.canons us a ++ Code.canons vs b
  | [], _, [], _, _ => by simp [Code.canons]
  | u :: us, vs, w :: a, b, h => by
    show u.canon w :: Code.canons (us ++ vs) (a ++ b) = u.canon w :: (Code.canons us a ++ Code.canons vs b)
    rw [canons_append (by simpa using h)]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem Encs.canon' {ts : List Sh} {vs : List V} {ws w1 : List W} {us : List IntTy} (H : Encs Λ L ts vs ws) (h : us.map some = ts.map Sh.ty ++ List.replicate w1.length (some u64)) :
    Code.canons us (ws ++ w1) = ws ++ w1 ∧ us.length = ts.length + w1.length := by
  obtain ⟨u1, u2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 h
  obtain ⟨c1, c2⟩ := H.canon h1.symm
  rw [canons_append (by have := H.len; omega), c1, canons_u64 h2 rfl]
  exact ⟨rfl, by have := congrArg List.length h2; simp at this; simp [c2, this]⟩

theorem Known.alike (N : Known Λ L mem Γ ρ K env m) : ∀ {js : List Nat} {ts : List Sh} {as : List Code.Atom}, alike K Γ js ts as = true →
    ∃ vs, Own.pick ρ js = some vs ∧ Encs Λ L ts vs (as.map (Code.Atom.eval env))
  | [], [], [], _ => ⟨[], rfl, trivial⟩
  | j :: js, t :: ts, a :: as, h => by
    simp only [Join.alike, Bool.and_eq_true] at h
    obtain ⟨v, a1, a2, a3⟩ := N.is h.1
    obtain ⟨vs, b1, b2⟩ := Known.alike N h.2
    exact ⟨v :: vs, by simp [Own.pick, a1, b1], ⟨a3, a2⟩, b2⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [Join.alike] at h

theorem made_get {n : Nat} {ts : List Sh} {i : Nat} : (made n ts)[i]? = (ts[i]?).map fun t => (t, some (.var (n + i), 0)) := by
  simp only [made, List.getElem?_map, List.getElem?_zipIdx]; cases ts[i]? <;> simp

theorem Known.made (N : Known Λ L mem Γ ρ K env m) {ts : List Sh} {vs : List V} {ws : List W} (H : Encs Λ L ts vs ws) : Known Λ L mem (made env.length ts ++ Γ) (vs ++ ρ) K (env ++ ws) m := by
  have N' := N.more ws
  refine ⟨fun i δ h => ?_, N'.sums, N'.ptrs, N'.elems⟩
  have hl : (Join.made env.length ts).length = ts.length := by simp [Join.made]
  by_cases hi : i < ts.length
  · rw [List.getElem?_append_left (by omega), made_get] at h
    obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨v, w, h3, h4, h5, h6⟩ := H.get h1
    subst h2
    exact ⟨v, by rw [List.getElem?_append_left (by have := H.len; omega)]; exact h3, by simp only [at_new h4]; exact h6, by simp only [Below, List.length_append]; have := H.len; omega⟩
  · rw [List.getElem?_append_right (by omega), hl] at h
    obtain ⟨v, a, b⟩ := N'.vars _ _ h
    exact ⟨v, by rw [List.getElem?_append_right (by have := H.len; omega), H.len.1]; exact a, b⟩

/-! ### What code that ends comes to -/

/-- The first of the words ws is the value v, if a t has a word. -/
def Back (Λ : Lays) (L : Map) (t : Sh) (v : V) (ws : List W) : Prop := (t.word = true → ∃ w r, ws = w :: r ∧ Enc Λ L t v w) ∧ (t.word = false → t = .unit ∧ v = .unit)

/-- What the program came to (r), against what the code comes to (`G`): kk words that say the value, of shape o; or the next round of the loop around, whose variables are Lp; or both stop. mem: the cells before. -/
def TailOk (Λ : Lays) (L : Map) (Z : Site) (d : Nat) (mem : List Cell) (m : Mem) (G : Code.Res → Prop) (kk : Nat) (Lp : Option (List Sh × Nat)) (o : Option Sh) (r : Own.Res × St) : Prop :=
  match r.1 with
  | .ok v => ∃ L' t ws m', Grow L L' ∧ o = some t ∧ ws.length = kk ∧ Back Λ L' t v ws ∧ Rep Λ Z L' d r.2.mem m' ∧ Moves Λ Z L mem r.2.mem m m' ∧ G (.val ws m')
  | .again us => ∃ L' ts ws b m', Grow L L' ∧ Lp = some (ts, b.length) ∧ Encs Λ L' ts us ws ∧ Rep Λ Z L' d r.2.mem m' ∧ Moves Λ Z L mem r.2.mem m m' ∧ G (.recur (ws ++ b) m')
  | .stop => ∃ q, Bad q ∧ G q
  | .err .. => False
  | _ => True

theorem TailOk.mono {G G' : Code.Res → Prop} {kk : Nat} {Lp Lp' : Option (List Sh × Nat)} {o o' : Option Sh} {r : Own.Res × St} (h : TailOk Λ L' Z d mem' m' G kk Lp o r) (g : Grow L L') (M : Moves Λ Z L mem mem' m m')
    (hG : ∀ q, G q → G' q) (hL : ∀ ts, Lp = some ts → Lp' = some ts) (ho : ∀ t, o = some t → o' = some t) : TailOk Λ L Z d mem m G' kk Lp' o' r := by
  obtain ⟨r, s⟩ := r
  cases r with
  | ok v => obtain ⟨L2, t, ws, m2, g2, a, b, c, d, e, f⟩ := h; exact ⟨L2, t, ws, m2, g.trans g2, ho _ a, b, c, d, M.trans g e, hG _ f⟩
  | again us => obtain ⟨L2, t, ws, b, m2, g2, a, c, d, e, f⟩ := h; exact ⟨L2, t, ws, b, m2, g.trans g2, hL _ a, c, d, M.trans g e, hG _ f⟩
  | stop => obtain ⟨q, a, b⟩ := h; exact ⟨q, a, hG _ b⟩
  | err => exact h
  | _ => trivial

theorem TailOk.leave {G : Code.Res → Prop} {kk : Nat} {Lp : Option (List Sh × Nat)} {o : Option Sh} {r : Own.Res × St} (h : TailOk Λ L Z (d + 1) mem m G kk Lp o r) (H : Rep Λ Z L d mem m) : TailOk Λ L Z d mem m G kk Lp o (r.1, r.2.leave (d + 1)) := by
  obtain ⟨r, s⟩ := r
  cases r with
  | ok v => obtain ⟨L2, t, ws, m2, g2, a, b, c, d', e, f⟩ := h; exact ⟨L2, t, ws, m2, g2, a, b, c, d'.leave, e.leave H.homes, f⟩
  | again us => obtain ⟨L2, t, ws, b, m2, g2, a, c, d', e, f⟩ := h; exact ⟨L2, t, ws, b, m2, g2, a, c, d'.leave, e.leave H.homes, f⟩
  | stop => exact h
  | err => exact h
  | _ => trivial

theorem SeqOk.leave {c c' : Code.Exp} {δ : Ds} {K' : Kn} {n' : Nat} {r : Own.Res × St} (h : SeqOk Λ L Z Q (d + 1) mem Γ ρ env m c δ K' n' c' r) (R : Rep Λ Z L d mem m) :
    SeqOk Λ L Z Q d mem Γ ρ env m c δ K' n' c' (r.1, r.2.leave (d + 1)) := by
  obtain ⟨r, s⟩ := r
  cases r with
  | ok v =>
    obtain ⟨L2, ws, m2, g, a, k1, c, d', e⟩ := h
    have live : ∀ c, (cont s.mem c).isSome → (cont (s.leave (d + 1)).mem c).isSome := fun c h => by
      obtain ⟨k, a, b⟩ := cont_some.1 h
      have := d'.homes d R.homes c k a b
      refine cont_some.2 ⟨k, ?_, b⟩
      simp only [St.leave, List.getElem?_map, a, Option.map_some]
      rw [ite_eq_right (by omega)]
    refine ⟨L2, ws, m2, g, a, ⟨k1.vars, k1.sums, fun x i u h => ?_, fun a x z i h => ?_⟩, c.leave, d'.leave R.homes, e⟩
    · obtain ⟨a, b, c, l, p, w, t, o, h1, h0, r⟩ := k1.ptrs x i u h; exact ⟨a, b, c, l, p, w, t, o, h1, live _ h0, r⟩
    · obtain ⟨b1, b2, b3, c, l, t, h1, h0, r⟩ := k1.elems a x z i h; exact ⟨b1, b2, b3, c, l, t, h1, live _ h0, r⟩
  | stop => exact h
  | err => exact h
  | again => exact h
  | _ => trivial

/-- What was run before. -/
theorem SeqOk.after {c c1 c' : Code.Exp} {δ : Ds} {K' : Kn} {n' : Nat} {r : Own.Res × St} {ws : List W} (h : SeqOk Λ L' Z Q d mem' Γ ρ (env ++ ws) m' c1 δ K' n' c' r) (g0 : Grow L L') (M : Moves Λ Z L mem mem' m m') (g : Runs Z.k Q env m c ws m' c1) :
    SeqOk Λ L Z Q d mem Γ ρ env m c δ K' n' c' r := by
  obtain ⟨r, s⟩ := r
  cases r with
  | ok v => obtain ⟨L2, ws', m2, g2, a, b, c, d, e⟩ := h; exact ⟨L2, ws ++ ws', m2, g0.trans g2, by simpa using a, by simpa using b, c, M.trans g0 d, g.trans e⟩
  | stop => obtain ⟨q, a, b⟩ := h; exact ⟨q, a, g _ b⟩
  | err => exact h
  | again => exact h
  | _ => trivial

/-- A borrow gives a name to what is there: it is forgotten again. -/
theorem SeqOk.pop {c c' : Code.Exp} {δ δ0 : Ds} {v0 : V} {K' : Kn} {n' : Nat} {r : Own.Res × St} (h : SeqOk Λ L Z Q d mem (δ0 :: Γ) (v0 :: ρ) env m c δ K' n' c' r) : SeqOk Λ L Z Q d mem Γ ρ env m c δ K' n' c' r := by
  obtain ⟨r, s⟩ := r
  cases r with
  | ok v =>
    obtain ⟨L2, ws', m2, g, a, b, c, d, e⟩ := h
    refine ⟨L2, ws', m2, g, a, ⟨fun i δ' hi => ?_, b.sums, b.ptrs, b.elems⟩, c, d, e⟩
    cases i with
    | zero => simp at hi; subst hi; exact b.vars 0 _ rfl
    | succ i => simp at hi; exact b.vars (i + 2) δ' (by simpa using hi)
  | stop => exact h
  | err => exact h
  | again => exact h
  | _ => trivial

theorem TailOk.seq {x r : Code.Exp} {kk : Nat} {o : Option Sh} {q : Own.Res × St} (N : Known Λ L mem Γ ρ K env m) (h : TailOk Λ L Z d mem m (Goes Z.k Q env m x) kk none o q) :
    SeqOk Λ L Z Q d mem Γ ρ env m (.bind x r) (back o env.length) K (env.length + kk) r q := by
  obtain ⟨q, s⟩ := q
  cases q with
  | ok v =>
    obtain ⟨L2, t, ws, m2, g, rfl, b, c, d, e, f⟩ := h
    refine ⟨L2, ws, m2, g, by simp [b], ((N.more ws).moves g e).push ?_, d, e, fun q g => f.bind g⟩
    cases ht : t.word
    · obtain ⟨rfl, rfl⟩ := c.2 ht; exact fun _ => rfl
    · obtain ⟨w, r', rfl, hw⟩ := c.1 ht
      have := at_new (env := env) (ws := w :: r') (i := 0) (w := w) rfl
      rw [Nat.add_zero] at this
      simp only [back, ht, ite_true]
      exact ⟨by simp only [this]; exact hw, by simp [Below]⟩
  | again us => obtain ⟨_, _, _, _, _, _, h, _⟩ := h; simp at h
  | stop => obtain ⟨q, a, b⟩ := h; exact ⟨q, a, b.bad a⟩
  | err => exact h
  | _ => trivial

theorem join_left {t u o : Option Sh} (h : join t u = some o) : (∀ x, t = some x → o = some x) ∧ (∀ x, u = some x → o = some x) := by
  cases t <;> cases u <;> simp [join] at h
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · obtain ⟨rfl, rfl⟩ := h; simp

/-! ### All of it -/

def GoesLoop (k : Stack) (Q : List Code.Fun) (env : List W) (m : Mem) (ts : List IntTy) (ws : List W) (b : Code.Exp) (r : Code.Res) : Prop := ∃ f0, ∀ f, f0 ≤ f → Code.evalLoop k Q f env m ts ws b = r
def GoesFun (k : Stack) (Q : List Code.Fun) (d : Code.Fun) (ws : List W) (m : Mem) (r : Code.Res) : Prop := ∃ f0, ∀ f, f0 ≤ f → Code.evalFun k Q f d ws m = r

section
variable (Λ Z Q) (P : Own.Prog) (World : Own.World) (F : Pairs)

def SeqAt (h n : Nat) : Prop := ∀ (L : Map) (Γ : List Ds) (K : Kn) (c : Code.Exp) (e : E) (ρ : List V) (env : List W) (m : Mem) (s : St) (θ : List Nat) (d : Nat), Known Λ L s.mem Γ ρ K env m → Rep Λ Z L d s.mem m →
  ∀ δ K' n' c', seq Λ Z.S F h Γ K env.length c e = some (δ, K', n', c') → SeqOk Λ L Z Q d s.mem Γ ρ env m c δ K' n' c' (Own.eval P World n d θ ρ s e)
def TailAt (h n : Nat) : Prop := ∀ (L : Map) (Γ : List Ds) (K : Kn) (c : Code.Exp) (e : E) (ρ : List V) (env : List W) (m : Mem) (s : St) (θ : List Nat) (d : Nat), Known Λ L s.mem Γ ρ K env m → Rep Λ Z L d s.mem m →
  ∀ kk Lp o, tail Λ Z.S F h Γ K env.length c kk Lp e = some o → TailOk Λ L Z d s.mem m (Goes Z.k Q env m c) kk Lp o (Own.eval P World n d θ ρ s e)
def EndAt (h n : Nat) : Prop := ∀ (L : Map) (Γ : List Ds) (K : Kn) (c : Code.Exp) (e : E) (ρ : List V) (env : List W) (m : Mem) (s : St) (θ : List Nat) (d : Nat), Known Λ L s.mem Γ ρ K env m → Rep Λ Z L d s.mem m →
  ∀ kk o, ending Λ Z.S F h Γ K env.length c kk e = some o → TailOk Λ L Z d s.mem m (Goes Z.k Q env m c) kk none o (Own.eval P World n d θ ρ s e)
def LoopAt (n : Nat) : Prop := ∀ (h : Nat) (L : Map) (Γ : List Ds) (K : Kn) (x : Code.Exp) (b : E) (ρ : List V) (env : List W) (s : St) (θ : List Nat) (d : Nat) (kk : Nat) (ts : List Sh) (y : Nat) (us : List IntTy) (o : Option Sh),
  tail Λ Z.S F h (made env.length ts ++ Γ) K (env.length + us.length) x kk (some (ts, y)) b = some o → us.map some = ts.map Sh.ty ++ List.replicate y (some u64) →
  ∀ (m : Mem) (vs : List V) (ws w1 : List W), Known Λ L s.mem Γ ρ K env m → Rep Λ Z L d s.mem m → Encs Λ L ts vs ws → w1.length = y → TailOk Λ L Z d s.mem m (GoesLoop Z.k Q env m us (ws ++ w1) x) kk none o (Own.rounds P World n d θ ρ s vs b)
def RunAt (n : Nat) : Prop := ∀ (L : Map) (f g : Nat) (ps : List Sh) (out : Sh) (x : Nat) (b : Code.Fun) (s : St) (d : Nat) (θ : List Nat) (m : Mem) (vs : List V) (ws : List W) (w0 : List W), w0.length = 1 + x → (f, g, ps, out, x) ∈ F → Q[g]? = some b →
  Rep Λ Z L d s.mem m → Encs Λ L ps vs ws → TailOk Λ L Z d s.mem m (GoesFun Z.k Q b (w0 ++ ws) m) (out.words + x) none (some out) (Own.run P World n d s f θ vs)
end

variable {P : Own.Prog} {World : Own.World} {F : Pairs}

theorem TailOk.loop {us : List IntTy} {Lp : Option (List Sh × Nat)} {ws : List W} {x : Code.Exp} {kk : Nat} {o : Option Sh} {r : Own.Res × St}
    (h : TailOk Λ L Z d mem m (Goes Z.k Q (env ++ ws) m x) kk Lp o r) (nr : ∀ us, r.1 ≠ .again us) : TailOk Λ L Z d mem m (GoesLoop Z.k Q env m us ws x) kk none o r := by
  have up : ∀ q, (∀ ws m, q ≠ .recur ws m) → Goes Z.k Q (env ++ ws) m x q → GoesLoop Z.k Q env m us ws x q := by
    rintro q hq ⟨a, h⟩
    refine ⟨a + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Code.evalLoop, h f (by omega)]
    try (cases q <;> first | rfl | exact (hq _ _ rfl).elim)
  obtain ⟨r, s⟩ := r
  cases r with
  | ok v => obtain ⟨L2, t, ws, m2, g, a, b, c, d, e, f⟩ := h; exact ⟨L2, t, ws, m2, g, a, b, c, d, e, up _ (by simp) f⟩
  | again us => exact (nr _ rfl).elim
  | stop => obtain ⟨q, a, b⟩ := h; exact ⟨q, a, up _ (by rcases a with rfl | rfl <;> simp) b⟩
  | err => exact h
  | _ => trivial

theorem all_right (hF : Fits Λ) (G : Z.Ok) (h0 : Nat) (hA : ∀ p ∈ F, agree1 Λ Z.S F h0 P Q p = true) :
    ∀ n, (∀ h, SeqAt Λ Z Q P World F h n ∧ TailAt Λ Z Q P World F h n ∧ EndAt Λ Z Q P World F h n) ∧ LoopAt Λ Z Q P World F n ∧ RunAt Λ Z Q P World F n := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun h => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp only [Own.eval, SeqOk]
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp only [Own.eval, TailOk]
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp only [Own.eval, TailOk]
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp only [Own.rounds, TailOk]
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp only [Own.run, TailOk]
  | succ n ih =>
    obtain ⟨ihE, ihL, ihR⟩ := ih
    refine ⟨fun h => ?_, ?_, ?_⟩
    · induction h with
      | zero => refine ⟨?_, ?_, ?_⟩ <;> intro _ _ _ _ _ _ _ _ _ _ _ _ _ <;> intros <;> simp_all [seq, tail, ending]
      | succ h ihh =>
        obtain ⟨ihS, ihT, ihN⟩ := ihh
        have S : SeqAt Λ Z Q P World F (h + 1) (n + 1) := by
          intro L Γ K c e ρ env m s θ d N R δ K' n' c' H
          -- a value that takes code of its own
          have inner : ∀ (e : E), (match eat Γ K env.length c with
              | (K, n, .bind x r) => let k := (ends x).getD 0; match tail Λ Z.S F h Γ K n x k none e with
                | some t => some (back t n, K, n + k, r)
                | none => none
              | _ => none) = some (δ, K', n', c') → SeqOk Λ L Z Q d s.mem Γ ρ env m c δ K' n' c' (Own.eval P World (n + 1) d θ ρ s e) := by
            intro e H
            split at H <;> try simp [-List.length_append] at H
            rename_i K1 n1 x r he
            obtain ⟨ws, h1, h2, h3⟩ := eat_ok (k := Z.k) (Q := Q) c K env N _ _ _ he
            subst h1
            split at H <;> simp [-List.length_append] at H
            obtain ⟨rfl, rfl, rfl, rfl⟩ := H
            exact ((ihT L Γ K1 x e ρ (env ++ ws) m s θ d h2 R _ _ _ (by assumption)).seq h2).after .refl .refl h3
          cases e <;> simp only [seq] at H <;> try (simp at H; done)
          case leaf l =>
            generalize he : eat Γ K env.length c = z at H
            obtain ⟨K1, n1, c1⟩ := z
            obtain ⟨ws, h1, h2, h3⟩ := eat_ok (k := Z.k) (Q := Q) c K env N _ _ _ he
            subst h1
            simp only [Own.eval]
            exact (leaf_ok (s := { s.note with did := l.notes s.note.mem.length ++ s.note.did }) hF G h2 R H).after .refl .refl h3
          case bind a b =>
            split at H <;> try simp [-List.length_append] at H
            rename_i δ1 K1 n1 c1 h1
            have A := (ihE h).1 L Γ K c a ρ env m s.note θ d N R _ _ _ _ h1
            simp only [Own.eval]
            unfold SeqOk at A
            generalize Own.eval P World n d θ ρ s.note a = z at A
            obtain ⟨r, s1⟩ := z
            cases r <;> simp only at A ⊢
            · obtain ⟨L2, ws, m2, g, rfl, a2, a3, a4, a5⟩ := A
              exact ((ihE h).1 _ _ K1 c1 b _ _ m2 s1 θ d a2 a3 _ _ _ _ H).pop.after g a4 a5
            · exact A
            all_goals trivial
          case call f rs js =>
            generalize he : eat Γ K env.length c = z at H
            obtain ⟨K1, n1, c1⟩ := z
            obtain ⟨ws, h1, h2, h3⟩ := eat_ok (k := Z.k) (Q := Q) c K env N _ _ _ he
            subst h1
            obtain ⟨⟨δ1, n2, c2⟩, h4, h5⟩ := Option.map_eq_some_iff.1 H
            simp [-List.length_append] at h5; obtain ⟨rfl, rfl, rfl, rfl⟩ := h5
            simp only [call] at h4
            split at h4 <;> try simp [-List.length_append] at h4
            rename_i g as0 r
            split at h4 <;> try simp [-List.length_append] at h4
            rename_i f' g' ps out x hf
            obtain ⟨⟨rfl, hal0, hal⟩, rfl, rfl, rfl⟩ := h4
            have hf1 : f' = f := by have := List.find?_some hf; simp at this; first | exact this | exact this.1
            have hf2 := List.mem_of_find?_eq_some hf
            subst hf1
            obtain ⟨vs, p1, p2⟩ := h2.alike hal
            have ag := hA _ hf2
            simp only [agree1] at ag
            split at ag <;> try simp at ag
            rename_i a b ha hb
            have T1 := ihR L _ _ _ _ _ b s.note d (rs.map (Own.rg θ)) m vs _ ((as0.take (1 + x)).map (Code.Atom.eval (env ++ ws))) (by simp; omega) hf2 hb R p2
            simp only [Own.eval, p1]
            refine SeqOk.after (TailOk.seq h2 (T1.mono .refl .refl ?_ (by simp) (by simp))) .refl .refl h3
            rintro q ⟨f0, hq⟩
            refine ⟨f0 + 1, fun f hf => ?_⟩
            obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
            obtain ⟨⟨_, prm, _⟩, _⟩ := ag
            obtain ⟨u1, us, hus, hu1, hu2⟩ := List.map_eq_append_iff.1 prm
            obtain ⟨c1, c2⟩ := p2.canon hu2.symm
            have l1 : u1.length = 1 + x := by simpa using congrArg List.length hu1
            have e0 : as0.map (Code.Atom.eval (env ++ ws)) = (as0.take (1 + x)).map (Code.Atom.eval (env ++ ws)) ++ (as0.drop (1 + x)).map (Code.Atom.eval (env ++ ws)) := by
              rw [← List.map_append, List.take_append_drop]
            simp only [Code.eval, hb, hus]
            rw [ite_eq_left (by simp [l1, c2, hal0]), e0, canons_append (by simp [l1]; omega), c1, canons_u64 hu1 (by simp; omega)]
            exact hq f (by omega)
          case region b =>
            simp only [Own.eval]
            exact ((ihE h).1 L Γ K c b ρ env m s.note (θ ++ [d + 1]) (d + 1) N R.up _ _ _ _ H).leave R
          case borrow u i b =>
            split at H <;> try (simp at H; done)
            rename_i δ1 h1
            obtain ⟨v, h2, h3⟩ := N.vars _ _ h1
            simp only [Own.eval, h2]
            exact ((ihE h).1 L _ K c b _ env m s.note (θ ++ [d + 1]) (d + 1) (N.push (h3.weak u)) R.up _ _ _ _ H).pop.leave R
          case ite => exact inner _ H
          case loop => exact inner _ H
          case halt => exact inner _ H
        have E' : EndAt Λ Z Q P World F (h + 1) (n + 1) := by
          intro L Γ K c e ρ env m s θ d N R kk o H
          simp only [ending] at H
          split at H <;> try simp [-List.length_append] at H
          rename_i δ1 K1 n1 c1 h1
          have A := ihS L Γ K c e ρ env m s θ d N R _ _ _ _ h1
          unfold SeqOk at A
          unfold TailOk
          generalize Own.eval P World (n + 1) d θ ρ s e = z at A
          obtain ⟨r, s1⟩ := z
          cases r <;> simp only at A ⊢
          · rename_i v
            obtain ⟨L2, ws, m2, g, rfl, a2, a3, a4, a5⟩ := A
            generalize he : eat (δ1 :: Γ) K1 (env ++ ws).length c1 = z at H
            obtain ⟨K2, n2, c2⟩ := z
            obtain ⟨ws2, _, b2, b3⟩ := eat_ok (k := Z.k) (Q := Q) c1 K1 _ a2 _ _ _ he
            simp only [done] at H
            obtain ⟨v', hv1, st⟩ := b2.vars 0 _ rfl
            simp at hv1; subst hv1
            split at H <;> try simp [-List.length_append] at H
            rename_i as
            have fin : ∀ as : List Code.Atom, Goes Z.k Q (env ++ ws ++ ws2) m2 (.ret as) (.val (as.map (Code.Atom.eval (env ++ ws ++ ws2))) m2) := fun as => Goes.one fun f => by simp only [Code.eval]
            split at H
            · rename_i t x
              cases as with
              | nil => simp at H
              | cons a as =>
              simp only at H
              split at H <;> simp at H
              rename_i hd1
              have H := And.intro hd1 H
              obtain ⟨⟨r1, r2, r3⟩, rfl⟩ := H
              refine ⟨L2, t, _, m2, g, rfl, by simpa using r1, ⟨fun _ => ⟨_, _, rfl, ?_⟩, by simp [r2]⟩, a3, a4, a5 _ (b3 _ (fin _))⟩
              rw [← b2.res a, r3]; exact st.1
            · simp at H
              obtain ⟨⟨r1, rfl⟩, rfl⟩ := H
              exact ⟨L2, .unit, _, m2, g, rfl, by simpa using r1, ⟨by simp [Sh.word], fun _ => ⟨rfl, st rfl⟩⟩, a3, a4, a5 _ (b3 _ (fin _))⟩
          · exact A
          all_goals trivial
        refine ⟨S, ?_, E'⟩
        intro L Γ K c e ρ env m s θ d N R kk Lp o H
        have fall : ∀ (e : E), ending Λ Z.S F h Γ K env.length c kk e = some o → TailOk Λ L Z d s.mem m (Goes Z.k Q env m c) kk Lp o (Own.eval P World (n + 1) d θ ρ s e) := fun e H =>
          (ihN L Γ K c e ρ env m s θ d N R kk o H).mono .refl .refl (fun _ h => h) (by simp) (fun _ h => h)
        cases e <;> simp only [tail] at H <;> try (exact fall _ H)
        case bind a b =>
          split at H <;> try simp [-List.length_append] at H
          rename_i δ1 K1 n1 c1 h1
          have A := (ihE h).1 L Γ K c a ρ env m s.note θ d N R _ _ _ _ h1
          simp only [Own.eval]
          unfold SeqOk at A
          generalize Own.eval P World n d θ ρ s.note a = z at A
          obtain ⟨r, s1⟩ := z
          cases r <;> simp only at A ⊢
          · obtain ⟨L2, ws, m2, g, rfl, a2, a3, a4, a5⟩ := A
            exact ((ihE h).2.1 _ _ K1 c1 b _ _ m2 s1 θ d a2 a3 _ _ _ H).mono g a4 a5 (fun _ h => h) (fun _ h => h)
          · exact A
          all_goals trivial
        case region b =>
          simp only [Own.eval]
          exact ((ihE h).2.1 L Γ K c b ρ env m s.note (θ ++ [d + 1]) (d + 1) N R.up _ _ _ H).leave R
        case borrow u i b =>
          split at H <;> try simp [-List.length_append] at H
          rename_i δ1 h1
          obtain ⟨v, h2, h3⟩ := N.vars _ _ h1
          simp only [Own.eval, h2]
          exact ((ihE h).2.1 L _ K c b _ env m s.note (θ ++ [d + 1]) (d + 1) (N.push (h3.weak u)) R.up _ _ _ H).leave R
        case ite i a b =>
          split at H
          · rename_i K1 n1 x y z he
            obtain ⟨ws, h1, h2, h3⟩ := eat_ok (k := Z.k) (Q := Q) c K env N _ _ _ he
            subst h1
            split at H <;> try simp [-List.length_append] at H
            rename_i hx
            obtain ⟨_, g1, ⟨bb, rfl, g2⟩, _⟩ := h2.is hx
            split at H <;> try simp [-List.length_append] at H
            rename_i t u h4 h5
            obtain ⟨j1, j2⟩ := join_left H
            have way : ∀ q w, Goes Z.k Q (env ++ ws) m w q → w = (if bb then y else z) → Goes Z.k Q env m c q := by
              rintro q w ⟨f0, hq⟩ rfl
              refine h3 _ ⟨f0 + 1, fun f hf => ?_⟩
              obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
              have := hq f (by omega)
              simp only [Code.eval, g2]
              cases bb <;> simpa using this
            simp only [Own.eval, g1]
            cases bb
            · exact ((ihE h).2.1 L Γ K1 z b ρ _ m s.note θ d h2 R _ _ _ h5).mono .refl .refl (fun q hq => way q _ hq rfl) (fun _ h => h) j2
            · exact ((ihE h).2.1 L Γ K1 y a ρ _ m s.note θ d h2 R _ _ _ h4).mono .refl .refl (fun q hq => way q _ hq rfl) (fun _ h => h) j1
          · exact fall _ H
        case loop js b =>
          split at H
          · rename_i K1 n1 us is x he
            obtain ⟨ws, h1, h2, h3⟩ := eat_ok (k := Z.k) (Q := Q) c K env N _ _ _ he
            subst h1
            split at H <;> try simp [-List.length_append] at H
            rename_i vs0 _
            obtain ⟨⟨hl, hal, hty⟩, H⟩ := H
            obtain ⟨vs, p1, p2⟩ := h2.alike hal
            have e0 : is.map (Code.Atom.eval (env ++ ws)) = (is.take vs0.length).map (Code.Atom.eval (env ++ ws)) ++ (is.drop vs0.length).map (Code.Atom.eval (env ++ ws)) := by
              rw [← List.map_append, List.take_append_drop]
            have l1 : ((is.drop vs0.length).map (Code.Atom.eval (env ++ ws))).length = us.length - vs0.length := by simp; omega
            obtain ⟨c1, c2⟩ := p2.canon' (w1 := (is.drop vs0.length).map (Code.Atom.eval (env ++ ws))) (by rw [l1]; simpa using hty)
            have A := ihL h L Γ K1 x b ρ (env ++ ws) s.note θ d kk _ _ us o H (by simpa using hty) m vs _ _ h2 R p2 l1
            simp only [Own.eval, p1]
            refine A.mono .refl .refl ?_ (by simp) (fun _ h => h)
            rintro q ⟨f0, hq⟩
            refine h3 _ ⟨f0 + 1, fun f hf => ?_⟩
            obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
            simp only [Code.eval]
            rw [ite_eq_left (by rw [l1] at c2; simp at c2; omega), e0, c1]; exact hq f (by omega)
          · exact fall _ H
        case recur js t =>
          split at H <;> try simp [-List.length_append] at H
          rename_i K1 n1 as he
          obtain ⟨ws, _, h2, h3⟩ := eat_ok (k := Z.k) (Q := Q) c K env N _ _ _ he
          cases Lp with
          | none => simp at H
          | some ts =>
          simp at H
          obtain ⟨⟨hl, hal⟩, rfl⟩ := H
          obtain ⟨vs, p1, p2⟩ := h2.alike hal
          simp only [Own.eval, p1]
          refine ⟨L, ts.1, _, (as.drop ts.1.length).map (Code.Atom.eval (env ++ ws)), m, .refl, ?_, p2, R, .refl, h3 _ (Goes.one fun f => ?_)⟩
          · obtain ⟨t1, t2⟩ := ts; simp at hl ⊢; omega
          · rw [← List.map_append, List.take_append_drop]; simp only [Code.eval]
        case halt t =>
          split at H
          · rename_i K1 n1 he
            obtain ⟨ws, _, h2, h3⟩ := eat_ok (k := Z.k) (Q := Q) c K env N _ _ _ he
            simp only [Own.eval]
            exact ⟨.stop, .inl rfl, h3 _ (Goes.one fun f => by simp only [Code.eval])⟩
          · exact fall _ H
    · -- the rounds of a loop
      intro h L Γ K x b ρ env s θ d kk ts y us o H hty m vs ws w1 N R E1 hw1
      subst hw1
      have len := E1.len
      obtain ⟨c1, c2⟩ := E1.canon' hty
      have A := (ihE h).2.1 L _ K x b _ (env ++ (ws ++ w1)) m s θ d (by rw [← List.append_assoc]; exact (N.made E1).more w1) R kk (some (ts, w1.length)) o
        (by rw [List.length_append, List.length_append, show ws.length + w1.length = us.length by omega]; exact H)
      simp only [Own.rounds]
      generalize Own.eval P World n d θ (vs ++ ρ) s b = z at A
      obtain ⟨r, s1⟩ := z
      cases r with
      | again us' =>
        obtain ⟨L2, ts', ws', w2, m2, g, e, a1, a2, a3, a4⟩ := A
        simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, e⟩ := e
        have len' := a1.len
        simp only
        rw [ite_eq_left (by omega)]
        refine (ihL h L2 Γ K x b ρ env s1 θ d kk ts _ us o H hty m2 us' ws' w2 (N.moves g a3) a2 a1 e.symm).mono g a3 ?_ (by simp) (fun _ h => h)
        rintro q ⟨f0, hq⟩
        obtain ⟨f1, hq1⟩ := a4
        refine ⟨max f0 f1 + 1, fun f hf => ?_⟩
        obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        simp only [Code.evalLoop, hq1 f (by omega)]
        rw [ite_eq_left (by rw [List.length_append]; omega), (a1.canon' (by rw [← e]; exact hty)).1]; exact hq f (by omega)
      | _ => exact A.loop (by simp)
    · -- a call
      intro L f g ps out x b s d θ m vs ws w0 hw0 hp hb R E1
      have ag := hA _ hp
      simp only [agree1, hb] at ag
      split at ag <;> try simp at ag
      rename_i a b' ha hb'
      simp at hb'; subst hb'
      obtain ⟨⟨hl, prm, outs, uo, _, slot, _, _⟩, ag⟩ := ag
      have N0 : Known Λ L s.mem [] [] {} w0 m := ⟨by simp, by simp, by simp, by simp⟩
      have N1 := N0.made E1
      simp only [hw0, List.append_nil] at N1
      have len := E1.len
      have key : ∀ o, tail Λ Z.S F h0 (made (1 + x) ps) {} (1 + x + ps.length) b.body (out.words + x) none a.body = some o → (∀ t, o = some t → t = out) →
          TailOk Λ L Z d s.mem m (GoesFun Z.k Q b (w0 ++ ws) m) (out.words + x) none (some out) (match Own.eval P World n d θ vs s a.body with | (.again _, s) => (.stuck, s) | r => r) := by
        intro o ho hto
        have A := (ihE h0).2.1 L (made (1 + x) ps) {} b.body a.body vs (w0 ++ ws) m s θ d N1 R _ _ o (by rw [List.length_append, hw0, len.2]; exact ho)
        have up : ∀ q q', b.ends q = q' → Goes Z.k Q (w0 ++ ws) m b.body q → GoesFun Z.k Q b (w0 ++ ws) m q' := by
          rintro q q' hq ⟨f0, h⟩
          refine ⟨f0 + 1, fun f hf => ?_⟩
          obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
          have pl : Code.place Z.k Q b m = .own := by simp only [Code.place, slot]
          simp only [Code.evalFun, pl, h f (by omega)]; exact hq
        generalize Own.eval P World n d θ vs s a.body = z at A
        obtain ⟨r, s1⟩ := z
        cases r with
        | ok v =>
          obtain ⟨L2, t, ws', m2, g, rfl, a1, a2, a3, a4, a5⟩ := A
          obtain rfl := hto t rfl
          refine ⟨L2, t, ws', m2, g, rfl, a1, a2, a3, a4, up _ _ ?_ a5⟩
          have ol : b.outs.length = t.words + x := by
            have := congrArg List.length outs
            simp only [List.length_map, List.length_append, List.length_replicate] at this
            rw [this]; unfold Sh.words; split <;> rfl
          simp only [Code.Fun.ends]
          rw [ite_eq_left (by omega)]
          congr 1
          cases ht : t.word
          · exact canons_u64 (by simpa [ht] using outs) (by rw [a1]; simp [Sh.words, ht])
          · obtain ⟨w, r', rfl, hw⟩ := a2.1 ht
            simp only [ht, ite_true, List.singleton_append] at outs
            simp only [List.length_cons, Sh.words, ht, ite_true] at a1
            cases hu : b.outs with
            | nil => simp [hu] at outs
            | cons u us =>
              simp only [hu, List.map_cons, List.cons.injEq] at outs
              show u.canon w :: Code.canons us r' = _
              rw [ty_canon outs.1.symm hw, canons_u64 outs.2 (by omega)]
        | again us => obtain ⟨_, _, _, _, _, _, h, _⟩ := A; simp at h
        | stop => obtain ⟨q, a, b'⟩ := A; exact ⟨q, a, up q q (by rcases a with rfl | rfl <;> rfl) b'⟩
        | err => exact A
        | _ => trivial
      simp only [Own.run, ha]
      rw [ite_eq_left (by omega)]
      split at ag <;> try simp at ag
      · rename_i t ht; exact key _ ht (by rintro _ ⟨⟩; exact ag)
      · rename_i ht; exact key _ ht (by simp)

/-- **Two readings that agree go the same way.** Function f of the program and its fellow g among the functions of the code, called with values and with the words
that stand for these, where memory says the same in both. The program comes to a value: the code comes to its word, memory says the same again, and no byte has changed
outside the addresses at which may be written. The program stops: the code stops, or a check that was left out would have failed. It ends with no error.
(Of a program that needs more than n steps nothing is said yet: take more. Nor of one that is `stuck` or takes what is `gone`: the types show that there is none.) -/
theorem agree_right {h0 : Nat} (hA : agree Λ Z.S F h0 P Q = true) (G : Z.Ok) {f g : Nat} {ps : List Sh} {out : Sh} {x : Nat} {b : Code.Fun} (hp : (f, g, ps, out, x) ∈ F) (hb : Q[g]? = some b)
    {s : St} {vs : List V} {ws : List W} {d : Nat} (R : Rep Λ Z L d s.mem m) (E1 : Encs Λ L ps vs ws) {w0 : List W} (hw0 : w0.length = 1 + x) (n : Nat) (θ : List Nat) :
    match Own.run P World n d s f θ vs with
    | (.ok v, s') => ∃ L' ws' m', Grow L L' ∧ GoesFun Z.k Q b (w0 ++ ws) m (.val ws' m') ∧ (if out.word then ∃ w r, ws' = w :: r ∧ r.length = x ∧ Enc Λ L' out v w else v = .unit) ∧ Rep Λ Z L' d s'.mem m' ∧ Moves Λ Z L s.mem s'.mem m m'
    | (.stop, _) => GoesFun Z.k Q b (w0 ++ ws) m .stop ∨ GoesFun Z.k Q b (w0 ++ ws) m .wrong
    | (.err .., _) | (.again _, _) => False
    | _ => True := by
  simp only [agree, Bool.and_eq_true, List.all_eq_true] at hA
  have A := (all_right (World := World) (layOk_fits hA.1) G h0 hA.2 n).2.2 L f g ps out x b s d θ m vs ws w0 hw0 hp hb R E1
  generalize Own.run P World n d s f θ vs = z at A
  obtain ⟨r, s'⟩ := z
  cases r with
  | ok v =>
    obtain ⟨L2, t, ws', m', g, e, a1, a2, a3, a4, a5⟩ := A
    simp at e; subst e
    refine ⟨L2, ws', m', g, a5, ?_, a3, a4⟩
    cases ht : out.word
    · exact (a2.2 ht).2
    · obtain ⟨w, r', rfl, hw⟩ := a2.1 ht
      simp only [List.length_cons, Sh.words, ht, ite_true] at a1
      exact ⟨w, r', rfl, by omega, hw⟩
  | stop => obtain ⟨q, a | a, b⟩ := A <;> subst a <;> simp [b]
  | again us => obtain ⟨_, _, _, _, _, _, h, _⟩ := A; simp at h
  | err => exact A
  | _ => trivial

end Ki.Join
