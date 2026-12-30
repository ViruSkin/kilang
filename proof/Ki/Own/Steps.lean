import Ki.Own.Par
/-!
# A run, step by step

`eval` says what a program comes to. Here the same run is a row of steps, each of which looks at the memory as it is then: so another thread can be thought of
between any two of them. `evalT_run`: with nothing in between it is `eval`. A step is what one leaf of the program does, a look through a reference, or the end of a region.
-/
namespace Ki.Own

/-- What is done at once. -/
inductive Act where
  /-- take down the state; that an error is caught -/
  | note | catch
  | leaf (θ : List Nat) (n : Nat) (ρ : List V) (l : Leaf)
  /-- what stands there -/
  | get (c : Nat) (p : List Step)
  /-- the array that is referred to -/
  | span (a : V)
  /-- the regions from d on end; r is passed on -/
  | leave (d : Nat) (r : Res)

def Act.run (P : Prog) (W : World) : Act → St → Res × St
  | .note, s => (.ok .unit, s.note)
  | .catch, s => (.ok .unit, s.catch)
  | .leaf θ n ρ l, s => Ki.Own.leaf P W θ n ρ { s with did := l.notes s.mem.length ++ s.did } l
  | .get c p, s => match s.at c p with | some v => (.ok v, s) | none => (.gone, s)
  | .span a, s => match a.span s with | some (some (c, o, m)) => (.ok (.cut c o m), s) | some none => (.gone, s) | none => (.stuck, s)
  | .leave d r, s => (r, s.leave d)

/-- A thread: it is done, or it does something and goes on with what that gave. -/
inductive Tr where
  | done (r : Res)
  | step (a : Act) (k : Res → Tr)

def Tr.run (P : Prog) (W : World) : Tr → St → Res × St
  | .done r, s => (r, s)
  | .step a k, s => (k (a.run P W s).1).run P W (a.run P W s).2
def Tr.bind : Tr → (Res → Tr) → Tr
  | .done r, f => f r
  | .step a k, f => .step a fun r => (k r).bind f

theorem Tr.run_bind {P : Prog} {W : World} (f : Res → Tr) : ∀ (t : Tr) (s : St), (t.bind f).run P W s = (f (t.run P W s).1).run P W (t.run P W s).2
  | .done _, _ => rfl
  | .step a k, s => by simp only [Tr.bind, Tr.run]; exact run_bind f _ _

mutual
def evalT (P : Prog) : Nat → Nat → List Nat → List V → E → Tr
  | 0, _, _, _, _ => .done .out
  | n + 1, d, θ, ρ, e => .step .note fun _ => match e with
    | .leaf l => .step (.leaf θ n ρ l) .done
    | .bind a b => (evalT P n d θ ρ a).bind fun | .ok v => evalT P n d θ (v :: ρ) b | r => .done r
    | .ite i a b => match ρ[i]? with
      | some (.bit true) => evalT P n d θ ρ a | some (.bit false) => evalT P n d θ ρ b | _ => .done .stuck
    | .loop js b => match pick ρ js with | some vs => roundsT P n d θ ρ vs b | none => .done .stuck
    | .recur js _ => match pick ρ js with | some vs => .done (.again vs) | none => .done .stuck
    | .call f rs js => match pick ρ js with | some vs => runT P n d f (rs.map (rg θ)) vs | none => .done .stuck
    | .callv i rs js => match ρ[i]?, pick ρ js with | some (.fn f), some vs => runT P n d f (rs.map (rg θ)) vs | _, _ => .done .stuck
    | .sw false k i arms e _ => match ρ[i]? with
      | some (.data g vs) => match P.D.arm k arms g vs.length with
        | some (some b) => evalT P n d θ (vs ++ ρ) b | some none => evalT P n d θ ρ e | none => .done .stuck
      | _ => .done .stuck
    | .sw true k i arms e _ => match ρ[i]? with
      | some (.ptr c p) => .step (.get c p) fun
        | .ok (.data g vs) => match P.D.arm k arms g vs.length with
          | some (some b) => evalT P n d θ ((List.range vs.length).map (fun i => .ptr c (p ++ [.part g i])) ++ ρ) b
          | some none => evalT P n d θ ρ e | none => .done .stuck
        | .ok _ => .done .stuck | r => .done r
      | _ => .done .stuck
    | .raise i t _ => match ρ[i]? with | some v => .done (.err t v) | none => .done .stuck
    | .try t e h => (evalT P n d θ ρ e).bind fun
      | .err u v => if u = t then .step .catch fun _ => evalT P n d θ (v :: ρ) h else .done (.err u v)
      | r => .done r
    | .halt _ => .done .stop
    | .region b => (evalT P n (d + 1) (θ ++ [d + 1]) ρ b).bind fun r => .step (.leave (d + 1) r) .done
    | .borrow _ i b => match ρ[i]? with
      | some v => (evalT P n (d + 1) (θ ++ [d + 1]) (v :: ρ) b).bind fun r => .step (.leave (d + 1) r) .done
      | none => .done .stuck
    | .split i j b => match ρ[i]?, ρ[j]? with
      | some a, some (.int x) => .step (.span a) fun
        | .ok (.cut c o m) => if x.toNat ≤ m then evalT P n d θ ([.cut c o x.toNat, .cut c (o + x.toNat) (m - x.toNat)] ++ ρ) b else .done .stop
        | r => .done r
      | _, _ => .done .stuck
    | .par _ _ _ a b => (evalT P n (d + 1) (θ ++ [d + 1]) ρ a).bind fun r => .step (.leave (d + 1) r) fun
      | .ok _ => (evalT P n (d + 1) (θ ++ [d + 1]) ρ b).bind fun r => .step (.leave (d + 1) r) .done
      | r => .done r
def roundsT (P : Prog) : Nat → Nat → List Nat → List V → List V → E → Tr
  | 0, _, _, _, _, _ => .done .out
  | n + 1, d, θ, ρ, vs, b => (evalT P n d θ (vs ++ ρ) b).bind fun | .again us => if us.length = vs.length then roundsT P n d θ ρ us b else .done .stuck | r => .done r
def runT (P : Prog) : Nat → Nat → Nat → List Nat → List V → Tr
  | 0, _, _, _, _ => .done .out
  | n + 1, d, f, rs, vs => match P.fns[f]? with
    | some g => if vs.length = g.sig.ps.length then (evalT P n d rs vs g.body).bind fun | .again _ => .done .stuck | r => .done r else .done .stuck
    | none => .done .stuck
end

/-- (both sides look at the same) -/
local macro "fin" : tactic => `(tactic| first | (simp only [*, Tr.run, Act.run, Tr.run_bind]; done) | (split <;> first | (simp_all [Tr.run, Act.run, Tr.run_bind]; done) | (split <;> simp_all [Tr.run, Act.run, Tr.run_bind])))
/-- The steps, with nothing between them, are the run. -/
theorem evalT_run (P : Prog) (W : World) : ∀ n, (∀ d θ ρ s e, (evalT P n d θ ρ e).run P W s = eval P W n d θ ρ s e) ∧
    (∀ d θ ρ s vs b, (roundsT P n d θ ρ vs b).run P W s = rounds P W n d θ ρ s vs b) ∧ (∀ d s f rs vs, (runT P n d f rs vs).run P W s = run P W n d s f rs vs) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ => by simp [evalT, eval, Tr.run], fun _ _ _ _ _ _ => by simp [roundsT, rounds, Tr.run], fun _ _ _ _ _ => by simp [runT, run, Tr.run]⟩
  | succ n ih =>
    obtain ⟨ev, ro, ru⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro d θ ρ s e
      cases e with
      | leaf l => simp only [evalT, Tr.run, Act.run, eval]
      | bind a b =>
        simp only [evalT, Tr.run, Act.run, Tr.run_bind, ev, eval]
        generalize eval P W n d θ ρ s.note a = r
        obtain ⟨r, s'⟩ := r
        cases r <;> simp only [Tr.run, ev]
      | ite i a b => simp only [evalT, eval]; split <;> fin
      | loop js b => simp only [evalT, eval]; split <;> fin
      | recur js _ => simp only [evalT, eval]; split <;> fin
      | call f rs js => simp only [evalT, eval]; split <;> fin
      | callv i rs js => simp only [evalT, eval]; split <;> fin
      | sw b k i arms e _ =>
        cases b with
        | false =>
          simp only [evalT, eval]
          split
          · split <;> fin
          · fin
        | true =>
          simp only [evalT, eval, Tr.run, Act.run]
          split
          · next c p hi =>
            simp only [Tr.run, Act.run, hi]
            cases s.note.at c p with
            | none => simp only [Tr.run]
            | some v =>
              cases v <;> simp only [Tr.run]
              cases P.D.arm _ _ _ _ with
              | none => simp only [Tr.run]
              | some o => cases o <;> simp only [ev]
          · fin
      | raise i t _ => simp only [evalT, eval]; split <;> fin
      | «try» t e h =>
        simp only [evalT, Tr.run, Act.run, Tr.run_bind, ev, eval]
        generalize eval P W n d θ ρ s.note e = r
        obtain ⟨r, s'⟩ := r
        cases r <;> simp only [Tr.run]
        split <;> fin
      | halt _ => simp only [evalT, Tr.run, Act.run, eval]
      | region b => simp only [evalT, Tr.run, Act.run, Tr.run_bind, ev, eval]
      | borrow u i b => simp only [evalT, eval]; split <;> fin
      | split i j b =>
        simp only [evalT, eval, Tr.run, Act.run]
        split
        · next a x h1 h2 =>
          simp only [Tr.run, Act.run, h1, h2]
          cases a.span s.note with
          | none => simp only [Tr.run]
          | some o => cases o with
            | none => simp only [Tr.run]
            | some o => obtain ⟨c, o, m⟩ := o; simp only; split <;> simp only [Tr.run, ev]
        · fin
      | par js ks zs a b =>
        simp only [evalT, Tr.run, Act.run, Tr.run_bind, ev, eval]
        generalize eval P W n (d + 1) (θ ++ [d + 1]) ρ s.note a = r
        obtain ⟨r, s'⟩ := r
        cases r <;> simp only [Tr.run_bind, Tr.run, ev, Act.run]
    · intro d θ ρ s vs b
      simp only [roundsT, rounds, Tr.run_bind, ev]
      generalize eval P W n d θ (vs ++ ρ) s b = r
      obtain ⟨r, s'⟩ := r
      cases r <;> simp only [Tr.run]
      split <;> simp only [Tr.run, ro]
    · intro d s f rs vs
      simp only [runT, run]
      cases P.fns[f]? with
      | none => simp only [Tr.run]
      | some g =>
        simp only
        split
        · simp only [Tr.run_bind, ev]
          generalize eval P W n d rs vs s g.body = r
          obtain ⟨r, s'⟩ := r
          cases r <;> simp only [Tr.run]
        · simp only [Tr.run]

/-! ### What was taken down is all there was -/

/-- The states a thread comes through. -/
def Tr.states (P : Prog) (W : World) : Tr → St → List St
  | .done _, s => [s]
  | .step a k, s => s :: (k (a.run P W s).1).states P W (a.run P W s).2

theorem Tr.states_self {P : Prog} {W : World} : ∀ (t : Tr) (s : St), s ∈ t.states P W s | .done _, _ => by simp [states] | .step .., _ => by simp [states]
theorem Tr.states_end {P : Prog} {W : World} : ∀ (t : Tr) (s : St), (t.run P W s).2 ∈ t.states P W s
  | .done _, _ => by simp [states, Tr.run] | .step .., _ => by simp only [states, Tr.run]; exact List.mem_cons_of_mem _ (states_end _ _)
theorem Tr.states_bind {P : Prog} {W : World} {f : Res → Tr} : ∀ {t : Tr} {s x : St}, x ∈ (t.bind f).states P W s → x ∈ t.states P W s ∨ x ∈ (f (t.run P W s).1).states P W (t.run P W s).2
  | .done _, _, _, h => .inr h
  | .step a k, s, x, h => by
    simp only [Tr.bind, states, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (states_bind h).imp .inr id

/-- The cells of the first d regions are as they were. -/
def Stay (d : Nat) (m m' : Mem) : Prop := ∀ (c : Nat) (k : Cell), m[c]? = some k → k.home ≤ d → m'[c]? = some k
theorem Stay.trans (a : Stay d m m') (b : Stay d m' m'') : Stay d m m'' := fun c k h e => b c k (a c k h e) e
theorem Stay.leave (s : St) (h : d < d') : Stay d s.mem (s.leave d').mem := by
  intro c k a b
  simp only [St.leave, List.getElem?_map, a, Option.map_some]
  rw [if_neg (by omega)]

/-- Is the state x, or what will be left of it when regions beyond d end, taken down in s, or what s is? -/
def Seen (d : Nat) (x s : St) : Prop := ∃ m, (.was m ∈ s.did ∨ m = s.mem) ∧ Stay d x.mem m
/-- Every state on the way is. -/
def Trail (P : Prog) (W : World) (d : Nat) (t : Tr) : Prop := ∀ s, (∀ e ∈ s.did, e ∈ (t.run P W s).2.did) ∧ ∀ x ∈ t.states P W s, Seen d x (t.run P W s).2
/-- ... if the first of them was. -/
def Trail' (P : Prog) (W : World) (d : Nat) (t : Tr) : Prop := ∀ s, (∀ e ∈ s.did, e ∈ (t.run P W s).2.did) ∧ ∀ x ∈ t.states P W s, x.mem = s.mem ∨ Seen d x (t.run P W s).2

section
variable {P : Prog} {W : World} {d : Nat} {t : Tr}
theorem Seen.keep {x s s' : St} (h : Seen d x s) (a : ∀ e ∈ s.did, e ∈ s'.did) (b : Seen d s s') : Seen d x s' := by
  obtain ⟨m, h | rfl, k⟩ := h
  · exact ⟨m, .inl (a _ h), k⟩
  · obtain ⟨m', h', k'⟩ := b; exact ⟨m', h', k.trans k'⟩
theorem Trail.weak (h : Trail P W d t) : Trail' P W d t := fun s => ⟨(h s).1, fun x a => .inr ((h s).2 x a)⟩
theorem Trail.done (r : Res) : Trail P W d (.done r) := fun s => ⟨fun _ h => h, fun x h => by simp [Tr.states] at h; subst h; exact ⟨x.mem, .inr rfl, fun _ _ a _ => a⟩⟩
theorem Trail.bind {f : Res → Tr} (h : Trail P W d t) (g : ∀ r, Trail P W d (f r)) : Trail P W d (t.bind f) := by
  intro s
  rw [Tr.run_bind]
  refine ⟨fun e a => (g _ _).1 e ((h s).1 e a), fun x a => ?_⟩
  rcases Tr.states_bind a with a | a
  · exact ((h s).2 x a).keep (g _ _).1 ((g _ _).2 _ (Tr.states_self _ _))
  · exact (g _ _).2 x a
theorem Trail.note {k : Tr} (h : Trail' P W d k) : Trail P W d (.step .note fun _ => k) := by
  intro s
  simp only [Tr.run, Act.run, Tr.states]
  have last := (h s.note).1 (.was s.mem) (by simp [St.note])
  refine ⟨fun e a => (h _).1 e (by simp [St.note, a]), fun x a => ?_⟩
  have here : ∀ {y : St}, y.mem = s.mem → Seen d y (k.run P W s.note).2 := fun e => ⟨s.mem, .inl last, fun c k a _ => e ▸ a⟩
  rcases List.mem_cons.1 a with rfl | a
  · exact here rfl
  · exact ((h _).2 x a).elim (fun e => here e) id
theorem Trail.catch {k : Tr} (h : Trail P W d k) : Trail P W d (.step .catch fun _ => k) := by
  intro s
  simp only [Tr.run, Act.run, Tr.states]
  refine ⟨fun e a => (h s.catch).1 e (by simp [St.catch, a]), fun x a => ?_⟩
  rcases List.mem_cons.1 a with rfl | a
  · obtain ⟨m, e, f⟩ := (h x.catch).2 _ (Tr.states_self _ _); exact ⟨m, e, f⟩
  · exact (h _).2 x a
theorem Trail.leave {k : Res → Tr} (a : d < d') (h : ∀ r, Trail P W d (k r)) : Trail P W d (.step (.leave d' r) k) := by
  intro s
  simp only [Tr.run, Act.run, Tr.states]
  refine ⟨(h r (s.leave d')).1, fun x b => ?_⟩
  rcases List.mem_cons.1 b with rfl | b
  · obtain ⟨m, e, f⟩ := (h r (x.leave d')).2 _ (Tr.states_self _ _)
    exact ⟨m, e, (Stay.leave x a).trans f⟩
  · exact (h _ _).2 x b
theorem Trail.last {a : Act} (h : ∀ s, ∀ e ∈ s.did, e ∈ (a.run P W s).2.did) : Trail' P W d (.step a .done) := fun s => ⟨h s, fun x b => by
  simp only [Tr.states, List.mem_cons, List.not_mem_nil, or_false] at b
  rcases b with rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨_, .inr rfl, fun _ _ a _ => a⟩⟩
theorem Trail.look {a : Act} {k : Res → Tr} (h : ∀ s, (a.run P W s).2 = s) (g : ∀ r, Trail P W d (k r)) : Trail' P W d (.step a k) := by
  intro s
  simp only [Tr.run, Tr.states, h]
  refine ⟨(g _ s).1, fun x b => ?_⟩
  rcases List.mem_cons.1 b with rfl | b
  · exact .inl rfl
  · exact .inr ((g _ s).2 x b)
end

theorem freeAll_did (D : Decls) : ∀ n l s r, freeAll D n l s = some r → r.2.did = s.did := by
  intro n
  induction n with
  | zero => intro l s r h; simp [freeAll] at h
  | succ n ih =>
    intro l s r h
    cases l with
    | nil => simp [freeAll] at h; subst h; rfl
    | cons x l =>
      obtain ⟨t, v⟩ := x
      simp only [freeAll] at h
      split at h
      · split at h
        · exact (ih _ _ _ h).trans rfl
        · simp at h; subst h; rfl
      · simp at h; subst h; rfl
      · exact ih _ _ _ h
      · split at h
        · exact ih _ _ _ h
        · simp at h; subst h; rfl
      · exact ih _ _ _ h

theorem put_did {s s' : St} (h : s.put c p v = some s') : s'.did = s.did := by
  simp only [St.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl

theorem leaf_did (P : Prog) (W : World) (θ : List Nat) (n : Nat) (ρ : List V) (s : St) (l : Leaf) : (leaf P W θ n ρ s l).2.did = s.did := by
  cases l <;> simp only [leaf]
  case drop t i =>
    split
    · cases h : freeAll P.D n [(t.sub θ, _)] s with
      | none => rfl
      | some r => exact freeAll_did _ _ _ _ _ h
    · rfl
  all_goals (repeat' split) <;> first | rfl | exact put_did (by assumption)

theorem Act.leaf_did {P : Prog} {W : World} (s : St) : ∀ e ∈ s.did, e ∈ ((Act.leaf θ n ρ l).run P W s).2.did := by
  intro e h; simp only [Act.run, Ki.Own.leaf_did]; simp [h]

theorem evalT_trail (P : Prog) (W : World) (b0 : Nat) : ∀ n, (∀ d θ ρ e, b0 ≤ d → Trail P W b0 (evalT P n d θ ρ e)) ∧
    (∀ d θ ρ vs b, b0 ≤ d → Trail P W b0 (roundsT P n d θ ρ vs b)) ∧ (∀ d f rs vs, b0 ≤ d → Trail P W b0 (runT P n d f rs vs)) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ => by rw [evalT]; exact .done _, fun _ _ _ _ _ _ => by rw [roundsT]; exact .done _, fun _ _ _ _ _ => by rw [runT]; exact .done _⟩
  | succ n ih =>
    obtain ⟨ev, ro, ru⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro d θ ρ e hd
      have out : ∀ {θ ρ e}, Trail P W b0 ((evalT P n (d + 1) θ ρ e).bind fun r => .step (.leave (d + 1) r) .done) :=
        fun {_ _ _} => (ev _ _ _ _ (by omega)).bind fun r => .leave (by omega) .done
      cases e with
      | leaf l => rw [evalT]; refine .note ?_; exact Trail.last Act.leaf_did
      | bind a b => rw [evalT]; refine .note ?_; exact ((ev _ _ _ _ hd).bind fun r => by cases r <;> first | exact ev _ _ _ _ hd | exact .done _).weak
      | sw u k i arms e t =>
        cases u with
        | false => rw [evalT]; refine .note ?_; refine Trail.weak ?_; repeat' split
                   all_goals first | exact ev _ _ _ _ hd | exact .done _
        | true =>
          rw [evalT]; refine .note ?_
          split
          · refine Trail.look (fun s => by simp only [Act.run]; split <;> rfl) fun r => ?_
            repeat' split
            all_goals first | exact ev _ _ _ _ hd | exact .done _
          · exact (Trail.done _).weak
      | «try» t e h => rw [evalT]; refine .note ?_; exact ((ev _ _ _ _ hd).bind fun r => by cases r <;> first | exact .done _ | (simp only; split <;> first | exact .catch (ev _ _ _ _ hd) | exact .done _)).weak
      | region b => rw [evalT]; refine .note ?_; exact out.weak
      | split i j b =>
        rw [evalT]; refine .note ?_
        split
        · refine Trail.look (fun s => by simp only [Act.run]; split <;> rfl) fun r => ?_
          repeat' split
          all_goals first | exact ev _ _ _ _ hd | exact .done _
        · exact (Trail.done _).weak
      | par js ks zs a b =>
        rw [evalT]; refine .note ?_
        refine Trail.weak ((ev _ _ _ _ (by omega)).bind fun r => .leave (by omega) fun r => ?_)
        cases r <;> first | exact out | exact .done _
      | _ =>
        rw [evalT]; refine .note ?_; refine Trail.weak ?_; repeat' split
        all_goals first | exact ev _ _ _ _ hd | exact ro _ _ _ _ _ hd | exact ru _ _ _ _ hd | exact out | exact .done _
    · intro d θ ρ vs b hd
      rw [roundsT]
      exact (ev _ _ _ _ hd).bind fun r => by cases r <;> first | exact .done _ | (simp only; split <;> first | exact ro _ _ _ _ _ hd | exact .done _)
    · intro d f rs vs hd
      rw [runT]
      split
      · split
        · exact (ev _ _ _ _ hd).bind fun r => by cases r <;> exact .done _
        · exact .done _
      · exact .done _
end Ki.Own
