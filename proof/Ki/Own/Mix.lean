import Ki.Own.Par
import Ki.Own.Local
/-!
# The branches of a `par` at the same time

`par_mix`: let the two branches run at the same time, one step of either after another in any order whatever (`Mix`). When both have come to their end,
each has given what it gives where they run one after the other, and the memory is the same, cell for cell. So it does not show in which order they ran.

A step here is one leaf of the model: a load, a store, a call of the world. That steps of machine code may be mixed as well, is `par_any` in `Code/Threads.lean`.
Each branch makes its cells in a place of its own, and they are named as they are where the branches run one after the other; its questions to the world are numbered so too.
-/
namespace Ki.Own
set_option linter.unusedSectionVars false

/-! ### Two threads in one memory -/

/-- What both have (the cells that were there before); the cells that either has made; how many questions it has asked; what it did; and what it has still to do. -/
structure Mix where
  base : Mem
  na : Mem
  nb : Mem
  qa : Nat
  qb : Nat
  da : List Ev
  db : List Ev
  a : Tr
  b : Tr

/-- The memory as the first thread sees it: without the cells of the other. -/
def Mix.sa (x : Mix) : St := ⟨x.base ++ x.na, x.qa, x.da⟩
/-- As the second one does. pad: dead cells, that take up the names of the cells of the first. -/
def Mix.sb (pad : Mem) (x : Mix) : St := ⟨x.base ++ (pad ++ x.nb), x.qb, x.db⟩

/-- One step of the first thread (`true`) or of the second; none if that has ended. -/
def Mix.step (P : Prog) (W : World) (pad : Mem) (x : Mix) : Bool → Mix
  | true => match x.a with
    | .done _ => x
    | .step a k => let r := a.run P W x.sa
      { x with base := r.2.mem.take x.base.length, na := r.2.mem.drop x.base.length, qa := r.2.asked, da := r.2.did, a := k r.1 }
  | false => match x.b with
    | .done _ => x
    | .step a k => let r := a.run P W (x.sb pad)
      { x with base := r.2.mem.take x.base.length, nb := r.2.mem.drop (x.base.length + pad.length), qb := r.2.asked, db := r.2.did, b := k r.1 }
/-- Steps in the order σ. -/
def Mix.runs (P : Prog) (W : World) (pad : Mem) (x : Mix) (σ : List Bool) : Mix := σ.foldl (Mix.step P W pad) x

/-! ### One thread, alone and among others -/

theorem look_app (h : c < m.length) : look (m ++ l) c π = look m c π := by simp [look, List.getElem?_append_left h]
theorem look_app_right {m l : Mem} (h : m.length ≤ c) : look (m ++ l) c π = look l (c - m.length) π := by simp [look, List.getElem?_append_right h]
theorem look_take {m : Mem} (h : c < n) : look (m.take n) c π = look m c π := by simp [look, List.getElem?_take, h]
theorem look_out {m : Mem} (h : m.length ≤ c) : look m c π = none := by simp [look, List.getElem?_eq_none h]
theorem look_more {m : Mem} : look m c (π ++ q) = (look m c π).bind (·.at q) := by simp only [look, at_append, Option.bind_assoc]
/-- What is the same on the outside everywhere under a place is the same there. -/
theorem look_ext {m m' : Mem} (h : ∀ q, (look m c (π ++ q)).map V.hd = (look m' c (π ++ q)).map V.hd) : look m c π = look m' c π := by
  have h0 := h []
  simp only [List.append_nil] at h0
  cases e : look m c π with
  | none => cases e' : look m' c π with
    | none => rfl
    | some w => simp [e, e'] at h0
  | some v => cases e' : look m' c π with
    | none => simp [e, e'] at h0
    | some w => rw [V.hd_ext v w fun q => by have := h q; simpa [look_more, e, e'] using this]
theorem mem_ext {m m' : Mem} (h : m.map frame = m'.map frame) (e : ∀ c, look m c [] = look m' c []) : m = m' := by
  have l : m.length = m'.length := by simpa using congrArg List.length h
  apply List.ext_getElem l
  intro i h1 h2
  have a := congrArg (·[i]?) h
  have b := e i
  have z : ∀ o : Option V, (o.bind fun v => v.at []) = o := by intro o; cases o <;> simp [V.at]
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq, frame, Prod.mk.injEq] at a
  simp only [look, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.bind_some, z] at b
  generalize m[i] = x at a b; generalize m'[i] = y at a b
  cases x; cases y; simp_all

variable {O O' : Zone} {P : Prog} {W : World}

/-- What stays in the one run stays in the other. -/
theorem Zone.Ok.stay {r1 r2 : Res × St} {s1 s2 : St} (K : O.Ok r1 r2 s1 s2) (a : O.Alike s1 s2) (h : ∀ q, look r1.2.mem c (π ++ q) = look s1.mem c (π ++ q)) :
    look r2.2.mem c π = look s2.mem c π := look_ext fun q => by
  by_cases z : O.Z c (π ++ q)
  · rw [← K.alike.at_ _ _ z, h q, a.at_ _ _ z]
  · exact K.kept2.hd _ _ z

/-- Thread t: s is its state where it runs alone, v what it sees of the mixture. R: the places it leaves as they were in m0. -/
structure Side (O : Zone) (P : Prog) (W : World) (R : Nat → List Step → Prop) (m0 : Mem) (t : Tr) (s v : St) : Prop where
  al : O.Alike s v
  cl : O.Closed s.mem
  o1 : O.Old s.mem
  o2 : O.Old v.mem
  loc : t.Local O P W
  ef : s.effs = v.effs
  still : ∀ x ∈ t.states P W s, ∀ c π, R c π → look x.mem c π = look m0 c π

theorem Side.step {R : Nat → List Step → Prop} (S : Side O P W R m0 (.step a k) s v) (hR : ∀ c π q, R c π → R c (π ++ q)) :
    (a.run P W s).1 = (a.run P W v).1 ∧ Side O P W R m0 (k (a.run P W v).1) (a.run P W s).2 (a.run P W v).2 ∧ O.Kept v.mem (a.run P W v).2.mem ∧
      ∀ c π, R c π → look (a.run P W v).2.mem c π = look v.mem c π := by
  obtain ⟨K, l⟩ := S.loc s v S.al S.cl S.o1 S.o2
  have sub : ∀ x ∈ (k (a.run P W s).1).states P W (a.run P W s).2, x ∈ (Tr.step a k).states P W s := fun x h => by simp only [Tr.states, List.mem_cons]; exact .inr h
  refine ⟨K.res, ⟨K.alike, K.closed, K.old1, K.old2, K.res ▸ l, ?_, K.res ▸ fun x h => S.still x (sub x h)⟩, K.kept2, fun c π h => K.stay S.al fun q => ?_⟩
  · obtain ⟨l, h1, h2⟩ := K.effs; rw [h1, h2, S.ef]
  · rw [S.still _ (sub _ (Tr.states_self _ _)) _ _ (hR _ _ q h), S.still _ (Tr.states_self _ _) _ _ (hR _ _ q h)]

/-- A step of one thread, as the other sees it. -/
theorem Side.cross {R R' : Nat → List Step → Prop} (S : Side O P W R m0 (.step a k) s v) (hR : ∀ c π q, R c π → R c (π ++ q)) (B : Side O' P W R' m1 t' s' w)
    (hv : v.mem = base ++ T1) (hw : w.mem = base ++ T2) (hz : ∀ c π, c < base.length → O'.Z c π → R c π) :
    ((a.run P W v).2.mem.take base.length).length = base.length ∧ Side O' P W R' m1 t' s' ⟨(a.run P W v).2.mem.take base.length ++ T2, w.asked, w.did⟩ := by
  obtain ⟨_, _, K, Q⟩ := S.step hR
  generalize (a.run P W v).2.mem = q at K Q
  have cell : ∀ c (h : c < base.length), ∃ k', q[c]? = some k' ∧ frame k' = frame base[c] ∧ (k'.v.isSome → base[c].v.isSome) := fun c h =>
    K.fr c base[c] (by rw [hv, List.getElem?_append_left h, List.getElem?_eq_getElem h])
  have hl : (q.take base.length).length = base.length := by
    rw [List.length_take]
    rcases Nat.eq_zero_or_pos base.length with e | e
    · rw [e]; simp
    · obtain ⟨_, h, _⟩ := cell (base.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.1 h).1; omega
  refine ⟨hl, ⟨fun c π z => ?_, ?_, B.al.asked⟩, B.cl, B.o1, ?_, B.loc, B.ef, B.still⟩
  · rw [B.al.at_ _ _ z, hw]
    by_cases h : c < base.length
    · rw [look_app h, look_app (m := q.take base.length) (by omega), look_take h, Q _ _ (hz _ _ h z), hv, look_app h]
    · rw [look_app_right (by omega), look_app_right (by omega), hl]
  · rw [B.al.sh, hw, List.map_append, List.map_append]
    congr 1
    apply List.ext_getElem?
    intro c
    by_cases h : c < base.length
    · obtain ⟨k', h1, h2, _⟩ := cell c h
      simp [List.getElem?_take, h, h1, h2]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · have o := B.o2
    rw [hw] at o
    refine ⟨by have := o.1; simp only [List.length_append, hl] at this ⊢; exact this, fun c k' hc e v' => ?_⟩
    by_cases h : c < base.length
    · obtain ⟨k1, h1, h2, h3⟩ := cell c h
      rw [List.getElem?_append_left (by omega), List.getElem?_take, if_pos h, h1] at e
      cases e
      have := o.2 c base[c] hc (by rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]) (h3 v')
      simp only [frame, Prod.mk.injEq] at h2
      rw [h2.1]; exact this
    · exact o.2 c k' hc (by rw [List.getElem?_append_right (by omega)] at e ⊢; rw [hl] at e; exact e) v'

/-- Dead cells stay as they are. -/
theorem pad_stays {base pad l m m' : Mem} (hp : ∀ k ∈ pad, k.v = none) (h : m = base ++ (pad ++ l))
    (K : ∀ (c : Nat) k, m[c]? = some k → ∃ k', m'[c]? = some k' ∧ frame k' = frame k ∧ (k'.v.isSome → k.v.isSome)) :
    m'.take base.length ++ (pad ++ m'.drop (base.length + pad.length)) = m' := by
  have cell : ∀ c (h : c < pad.length), m'[base.length + c]? = some pad[c] := fun c hc => by
    obtain ⟨k', h1, h2, h3⟩ := K (base.length + c) pad[c] (by
      rw [h, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]; simp)
    have h4 := hp pad[c] (List.getElem_mem hc)
    rw [h4] at h3
    rw [h1]; congr 1
    generalize pad[c] = y at h2 h4
    cases k'; cases y
    simp only [frame, Prod.mk.injEq] at h2 h4 h3
    obtain ⟨rfl, rfl⟩ := h2; subst h4
    simpa using h3
  have mid : pad = (m'.drop base.length).take pad.length := by
    apply List.ext_getElem?
    intro c
    by_cases hc : c < pad.length
    · rw [List.getElem?_take, if_pos hc, List.getElem?_drop, cell c hc, List.getElem?_eq_getElem hc]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  calc _ = m'.take base.length ++ ((m'.drop base.length).take pad.length ++ (m'.drop base.length).drop pad.length) := by rw [← mid, List.drop_drop]
    _ = m' := by rw [List.take_append_drop, List.take_append_drop]

/-! ### The mixture -/

/-- The mixture, on its way from m0: either thread is where it would be alone (and comes to fa, fb there); what neither can reach is as it was. -/
structure Mix.On (P : Prog) (W : World) (A B : Zone) (Ra Rb : Nat → List Step → Prop) (m0 pad : Mem) (fa fb : Res × St) (x : Mix) : Prop where
  len : x.base.length = m0.length
  ex : ∃ sa sb, Side A P W Rb m0 x.a sa x.sa ∧ Side B P W Ra m0 x.b sb (x.sb pad) ∧ x.a.run P W sa = fa ∧ x.b.run P W sb = fb
  rest : ∀ c π, c < m0.length → ¬ A.Z c π → ¬ B.Z c π → (look x.base c π).map V.hd = (look m0 c π).map V.hd

theorem Mix.On.step {A B : Zone} {Ra Rb : Nat → List Step → Prop} {x : Mix} (h : x.On P W A B Ra Rb m0 pad fa fb)
    (ha : ∀ c π q, Ra c π → Ra c (π ++ q)) (hb : ∀ c π q, Rb c π → Rb c (π ++ q)) (za : ∀ c π, c < m0.length → A.Z c π → Ra c π) (zb : ∀ c π, c < m0.length → B.Z c π → Rb c π) (hp : ∀ k ∈ pad, k.v = none) (i : Bool) :
    (x.step P W pad i).On P W A B Ra Rb m0 pad fa fb := by
  obtain ⟨len, ⟨sa, sb, SA, SB, ea, eb⟩, rest⟩ := h
  cases i with
  | true =>
    simp only [Mix.step]
    split
    · exact ⟨len, ⟨sa, sb, SA, SB, ea, eb⟩, rest⟩
    · next a k e =>
      rw [e] at SA ea
      obtain ⟨r, S', K, _⟩ := SA.step hb
      obtain ⟨hl, B'⟩ := SA.cross hb SB (base := x.base) (T1 := x.na) (T2 := pad ++ x.nb) rfl rfl (len ▸ zb)
      refine ⟨hl.trans len, ⟨(a.run P W sa).2, sb, ?_, B', ?_, eb⟩, fun c π hc n1 n2 => ?_⟩
      · simp only [Mix.sa, List.take_append_drop]; exact S'
      · simp only [Tr.run] at ea; rw [← r]; exact ea
      · rw [← rest c π hc n1 n2, look_take (len ▸ hc), K.hd c π n1]; simp only [Mix.sa]; rw [look_app (len ▸ hc)]
  | false =>
    simp only [Mix.step]
    split
    · exact ⟨len, ⟨sa, sb, SA, SB, ea, eb⟩, rest⟩
    · next a k e =>
      rw [e] at SB eb
      obtain ⟨r, S', K, _⟩ := SB.step ha
      obtain ⟨hl, A'⟩ := SB.cross ha SA (base := x.base) (T1 := pad ++ x.nb) (T2 := x.na) rfl rfl (len ▸ za)
      refine ⟨hl.trans len, ⟨sa, (a.run P W sb).2, A', ?_, ea, ?_⟩, fun c π hc n1 n2 => ?_⟩
      · have := pad_stays hp (m := (x.sb pad).mem) (m' := (a.run P W (x.sb pad)).2.mem) rfl K.fr
        simp only [Mix.sb] at this ⊢; rw [this]; exact S'
      · simp only [Tr.run] at eb; rw [← r]; exact eb
      · rw [← rest c π hc n1 n2, look_take (len ▸ hc), K.hd c π n2]; simp only [Mix.sb]; rw [look_app (len ▸ hc)]

theorem Mix.On.runs {A B : Zone} {Ra Rb : Nat → List Step → Prop} (ha : ∀ c π q, Ra c π → Ra c (π ++ q)) (hb : ∀ c π q, Rb c π → Rb c (π ++ q))
    (za : ∀ c π, c < m0.length → A.Z c π → Ra c π) (zb : ∀ c π, c < m0.length → B.Z c π → Rb c π) (hp : ∀ k ∈ pad, k.v = none) :
    ∀ (σ : List Bool) {x : Mix}, x.On P W A B Ra Rb m0 pad fa fb → (x.runs P W pad σ).On P W A B Ra Rb m0 pad fa fb
  | [], _, h => h
  | i :: σ, _, h => Mix.On.runs ha hb za zb hp σ (h.step ha hb za zb hp i)

/-- Both have ended: s1 is where the first one ends, s2 where the second one does that starts there. -/
theorem Mix.On.ends {A B : Zone} {Ra Rb : Nat → List Step → Prop} {x : Mix} {s0a s0b s0 s1 s2 : St} {ra rb : Res} (h : x.On P W A B Ra Rb s0.mem pad fa fb)
    (e1 : x.a = .done r1) (e2 : x.b = .done r2) (hpad : pad.map frame = (s1.mem.drop s0.mem.length).map frame)
    (hz : ∀ c π, B.Z c π → c < s0.mem.length ∨ s0.mem.length + pad.length ≤ c) (hA : ∀ c π, s0.mem.length ≤ c → A.Z c π) (hB : ∀ c π, s0.mem.length + pad.length ≤ c → B.Z c π)
    (Ka : A.Ok fa (ra, s1) s0a s0) (Kb : B.Ok fb (rb, s2) s0b s1) (d1 : s0a.did = []) (d2 : s0b.did = []) :
    r1 = ra ∧ r2 = rb ∧ x.base ++ (x.na ++ x.nb) = s2.mem ∧ s2.effs = (x.sb pad).effs ++ (x.sa.effs ++ s0.effs) := by
  obtain ⟨len, ⟨sa, sb, SA, SB, ea, eb⟩, rest⟩ := h
  rw [e1] at ea; rw [e2] at eb
  simp only [Tr.run] at ea eb
  subst ea; subst eb
  have fA := SA.al.sh.symm.trans Ka.alike.sh
  have fB := SB.al.sh.symm.trans Kb.alike.sh
  simp only [Mix.sa, Mix.sb, List.map_append] at fA fB
  have fn : x.na.map frame = pad.map frame := by
    rw [hpad, List.map_drop, ← fA, List.drop_left' (by simp [len])]
  have ln : x.na.length = pad.length := by simpa using congrArg List.length fn
  refine ⟨Ka.res, Kb.res, mem_ext ?_ fun c => look_ext fun q => ?_, ?_⟩
  · simp only [List.map_append, fn]; exact fB
  · simp only [List.nil_append]
    -- (what the second one reaches is as it leaves it; what it does not reach, as the first one leaves it)
    have inB : B.Z c q → look (x.sb pad).mem c q = look s2.mem c q := fun z => (SB.al.at_ _ _ z).symm.trans (Kb.alike.at_ _ _ z)
    have inA : A.Z c q → look x.sa.mem c q = look s1.mem c q := fun z => (SA.al.at_ _ _ z).symm.trans (Ka.alike.at_ _ _ z)
    by_cases h1 : c < s0.mem.length
    · rw [look_app (len ▸ h1)]
      simp only [Mix.sa, Mix.sb, look_app (len ▸ h1 : c < x.base.length)] at inA inB
      by_cases zB : B.Z c q
      · rw [inB zB]
      · have k2 := Kb.kept2.hd c q zB
        rw [k2]
        by_cases zA : A.Z c q
        · rw [inA zA]
        · rw [rest c q h1 zA zB]; exact (Ka.kept2.hd c q zA).symm
    · by_cases h2 : c < s0.mem.length + pad.length
      · have zB : ¬ B.Z c q := fun z => by have := hz _ _ z; omega
        have k2 := Kb.kept2.hd c q zB
        rw [k2, ← inA (hA _ _ (by omega)), ← List.append_assoc, look_app (by simp; omega)]; rfl
      · rw [← inB (hB _ _ (by omega))]
        simp only [Mix.sb]
        rw [look_app_right (by omega), look_app_right (by omega), look_app_right (by omega), look_app_right (by omega), ln]
  · obtain ⟨l, h1, h2⟩ := Ka.effs; obtain ⟨k, h3, h4⟩ := Kb.effs
    have z1 : s0a.effs = [] := by simp [St.effs, d1]
    have z2 : s0b.effs = [] := by simp [St.effs, d2]
    simp only [z1, z2, List.append_nil] at h1 h3
    rw [h4, h2, ← SA.ef, ← SB.ef, h1, h3]

/-- Whatever was done so far, there is an order in which both come to their end. -/
theorem Mix.can_end (P : Prog) (W : World) (pad : Mem) (x : Mix) : ∃ σ r1 r2, (x.runs P W pad σ).a = .done r1 ∧ (x.runs P W pad σ).b = .done r2 := by
  have second : ∀ (t : Tr) (x : Mix) r1, x.a = .done r1 → x.b = t → ∃ σ r2, (x.runs P W pad σ).a = .done r1 ∧ (x.runs P W pad σ).b = .done r2 := by
    intro t
    induction t with
    | done r => exact fun x r1 h1 h2 => ⟨[], r, h1, h2⟩
    | step a k ih =>
      intro x r1 h1 h2
      obtain ⟨σ, r2, h3⟩ := ih (a.run P W (x.sb pad)).1 (x.step P W pad false) r1 (by simp only [Mix.step, h2]; exact h1) (by simp only [Mix.step, h2])
      exact ⟨false :: σ, r2, h3⟩
  have first : ∀ (t : Tr) (x : Mix), x.a = t → ∃ σ r1 r2, (x.runs P W pad σ).a = .done r1 ∧ (x.runs P W pad σ).b = .done r2 := by
    intro t
    induction t with
    | done r => exact fun x h1 => by obtain ⟨σ, r2, h⟩ := second x.b x r h1 rfl; exact ⟨σ, r, r2, h⟩
    | step a k ih =>
      intro x h1
      obtain ⟨σ, r1, r2, h3⟩ := ih (a.run P W x.sa).1 (x.step P W pad true) (by simp only [Mix.step, h1])
      exact ⟨true :: σ, r1, r2, h3⟩
  exact first x.a x rfl

/-! ### The branches of a checked `par` -/

/-- A branch, with the end of its region. -/
def branch (P : Prog) (n d : Nat) (θ : List Nat) (ρ : List V) (e : E) : Tr := (evalT P n (d + 1) (θ ++ [d + 1]) ρ e).bind fun r => .step (.leave (d + 1) r) .done
theorem branch_run : (branch P n d θ ρ e).run P W s = ((eval P W n (d + 1) (θ ++ [d + 1]) ρ s e).1, (eval P W n (d + 1) (θ ++ [d + 1]) ρ s e).2.leave (d + 1)) := by
  simp only [branch, Tr.run_bind, Tr.run, Act.run, (evalT_run P W n).1]

theorem Tr.Local.states : ∀ {t : Tr} {s : St}, t.Local O P W → O.Closed s.mem → O.Old s.mem → ∀ x ∈ t.states P W s, O.Kept s.mem x.mem
  | .done _, s, _, _, _, x, hx => by simp only [Tr.states, List.mem_singleton] at hx; subst hx; exact .refl
  | .step a k, s, h, c, o, x, hx => by
    simp only [Tr.states, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact .refl
    · obtain ⟨K, l⟩ := h s s ⟨fun _ _ _ => rfl, rfl, rfl⟩ c o o
      exact K.kept1.trans (Tr.Local.states l K.closed K.old1 x hx)

/-- What the values r lead to in m, and all cells from start on. -/
def zone (m : Mem) (r : V → Prop) (start d : Nat) : Zone where
  Z c π := start ≤ c ∨ c < m.length ∧ Reach m r c π
  start := start
  d := d
  ext := fun _ _ _ h => h.imp id fun h => ⟨h.1, h.2.ext⟩
  own := fun _ _ h => .inl h

theorem apart_symm {D : Decls} {Γ : Env} (h : apart D Γ js ks zs = true) : apart D Γ ks js zs = true := by
  simp only [apart, List.all_eq_true] at h ⊢
  intro x hx
  have := h x hx
  simp only [Bool.or_eq_true] at this ⊢
  rcases this with ((h | h) | h) | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inr h)
  · exact .inl (.inl (.inr h))
  · exact .inr h

section
attribute [local instance] Fz.none
variable {κ : Type} {K : κ → Option Sl} {m : Mem} {G : Gh} {d : Nat} {θ : List Nat} {Γ : Env} {ρ : List V}

/-- The second branch has the same whether the first one has run or not. -/
theorem seen_after {D : Decls} {Δ : Env} (ha : apart D Γ js ks zs = true) (S : Same D keep (seen D n ks zs Γ) Δ) :
    seen D n js zs (after D ks zs Γ Δ) = seen D n js zs Γ := by
  apply List.ext_getElem?
  intro i
  simp only [seen, List.getElem?_mapIdx, after_get]
  cases h0 : Γ[i]? with
  | none => rfl
  | some x =>
    obtain ⟨t, mk⟩ := x
    simp only [Option.map_some, Option.some.injEq]
    cases hj : js.contains i with
    | true => simp
    | false =>
      cases hh : held D ks zs i t with
      | true => simp
      | false =>
        obtain ⟨m', h1, h2⟩ := S.2 i t mk (seen_own h0 hh)
        have : m' = mk := by
          rcases h2 with h2 | ⟨rfl, h3, _, _⟩
          · exact h2
          · have q := List.all_eq_true.1 ha ((t, .free), i) (List.mem_zipIdx_iff_getElem?.2 (by simpa using h0))
            simp only [held, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hh
            obtain ⟨hh1, hh2⟩ := hh
            simp only [h3, hj, hh1, Bool.or_false, Bool.false_or] at q
            rcases hh2 with hh2 | hh2
            · revert q; rw [hh2]; simp
            · simp [h3] at hh2
        subst this
        simp [h1]

theorem look_pad {m pad : Mem} (hp : ∀ k ∈ pad, k.v = none) (c : Nat) (π : List Step) : look (m ++ pad) c π = look m c π := by
  by_cases h : c < m.length
  · exact look_app h
  · rw [look_app_right (by omega), look_out (m := m) (by omega)]
    simp only [look]
    cases e : pad[c - m.length]? with
    | none => rfl
    | some k => simp [hp k (List.mem_of_getElem? e)]
/-- Dead cells change nothing. -/
theorem Inv.pad {S : κ → Option Sl} {pad : Mem} (I : Inv P d S m G) (hp : ∀ k ∈ pad, k.v = none) : Inv P d S (m ++ pad) G := by
  have o : ∀ {l p t k}, Occ P S (m ++ pad) G l p t k → Occ P S m G l p t k := by
    intro l p t k o
    cases o with
    | var a b c e z => exact .var a b c e z
    | cell a b c e => exact .cell a b (by rwa [look_pad hp] at c) e
  exact {
    ty := I.ty
    cel := fun c h => by rw [List.getElem?_append_left (I.lt h)]; exact I.cel c h
    al := fun l p t k l' p' t' k' h1 h2 => I.al _ _ _ _ _ _ _ _ (o h1) (o h2)
    cov := fun c π κ u l p t k h1 h2 h3 => I.cov _ _ _ _ _ _ _ _ h1 h2 (o h3)
    here := fun l p t k h => by have := I.here _ _ _ _ (o h); cases p <;> simp only [Here, look_pad hp] at this ⊢ <;> exact this
    lk := fun l p t κ u h => I.lk _ _ _ _ _ (o h)
    dz := I.dz
    fz := fun _ _ h => False.elim h
    away := fun _ _ _ _ _ _ _ _ _ h => False.elim h }

/-- What a branch reaches lives, in a region that was there before. -/
theorem reach_lives (hD : P.D.Fine) (I : Inv P d (Fm θ Γ ρ K) m G) (w : Within θ.length Γ) {js zs : List Nat} (h : Reach m (Uses (seen P.D θ.length js zs Γ) ρ) c π) :
    c < m.length ∧ ∃ k, m[c]? = some k ∧ k.home ≤ d := by
  have J := I.part w js zs
  obtain ⟨l, p, t, k, o, h1, _⟩ := h.occ (fun _ => True) J (by
    rintro v ⟨i, t, mk, a, b, e⟩
    have : ∃ s, slot (θ ++ [d + 1]) t v mk = some s ∧ s.v = v ∧ ∀ κ, s.m ≠ some (κ, true) := by
      rcases b with rfl | ⟨κ, rfl⟩ <;> exact ⟨_, rfl, rfl, by simp⟩
    obtain ⟨s, h1, h2, h3⟩ := this
    exact ⟨.inl i, s, by simp only [Sum.elim_inl]; rw [fr_get a e]; exact h1, h2, h3, trivial⟩)
  have lv := ((o.has J).tgt o.pt (o.upto J) h1.to).1
  obtain ⟨v, e, _, _, _, hh⟩ := I.cel _ lv
  exact ⟨I.lt lv, _, e, hh⟩

/-- A branch leaves what the other one reaches as it is, all the way. -/
theorem branch_still (hW : W.Good P) (hP : P.check = true) (n : Nat) {x : At} {s : St} {e : E} {keep : Nat} {F : List String} {t : T} {Δ : Env} {js ks zs : List Nat}
    (hn : W.Near P) (hx : Rel x θ d) (hk : keep ≤ Γ.length) (hl : ρ.length = Γ.length)
    (I : Inv P d (Fm θ Γ ρ K) s.mem G) (hs : stay x.n Γ none = true) (ha : apart P.D Γ js ks zs = true)
    (he : infer P { x with n := x.n + 1 } keep (seen P.D x.n ks zs Γ) none [] F e = some (t, Δ))
    (hr : (eval P W n (d + 1) (θ ++ [d + 1]) ρ s e).1 = .ok v) (h0 : s.did = [])
    (hK : ∀ y ∈ (branch P n d θ ρ e).states P W s, O.Kept s.mem y.mem) :
    ∀ y ∈ (branch P n d θ ρ e).states P W s, ∀ c π, Reach s.mem (Uses (seen P.D x.n js zs Γ) ρ) c π → look y.mem c π = look s.mem c π := by
  intro y hy c π z
  have hD : P.D.Fine := by
    have h := hP
    simp only [Prog.check, Bool.and_eq_true] at h
    exact Decls.ok_fine h.1
  have w := (stay_within hs).1
  have T : Trail P W d (branch P n d θ ρ e) := ((evalT_trail P W d n).1 _ _ _ _ (by omega)).bind fun r => .leave (by omega) fun r => .done r
  obtain ⟨m, h1, h2⟩ := (T s).2 y hy
  obtain ⟨p1, p2⟩ := par_apart hW hP n hn hx hk hl I hs ha he hr c π z
  obtain ⟨_, k, hk0, hh⟩ := reach_lives hD I (by rw [hx.len]; exact w) (by rw [hx.len]; exact z)
  obtain ⟨k', k1, k2, _⟩ := (hK y hy).fr c k hk0
  have hh' : k'.home ≤ d := by simp only [frame, Prod.mk.injEq] at k2; omega
  have hm := h2 c k' k1 hh'
  have same : look y.mem c π = look m c π := by simp [look, k1, hm]
  rw [same]
  rw [branch_run] at h1
  rcases h1 with h1 | rfl
  · rcases p2 m h1 with h | h
    · rw [h0] at h; simp at h
    · exact h
  · rw [← p1]
    generalize (eval P W n (d + 1) (θ ++ [d + 1]) ρ s e).2 = q at hm ⊢
    cases e0 : q.mem[c]? with
    | none => simp [St.leave, e0] at hm
    | some k3 =>
      rw [look_leave e0]
      have : k3.home = k'.home := by
        simp only [St.leave, List.getElem?_map, e0, Option.map_some, Option.some.injEq] at hm
        rw [← hm]; split <;> rfl
      rw [if_neg (by omega)]

/-- A branch keeps to its zone. -/
theorem branch_local (hP : P.check = true) (hL : W.Local) {x : At} {e : E} {keep : Nat} {F : List String} {Δ : Env} (hd : O.d = d)
    (he : infer P x keep Γ none [] F e = some (t, Δ)) (hk : keep ≤ Γ.length) (A : Avail O Γ ρ) : (branch P n d θ ρ e).Local O P W := by
  unfold branch
  refine .bind (fun r hr => ?_) ?_
  · intro s1 s2 h1 h2 h3 h4; exact ⟨.leave h1 h2 h3 h4 (by omega) hr, hr⟩
  · exact ((evalT_local hP hL n).1 _ _ _ _ _ _ _ _ _ _ _ _ (by omega) he hk A)

theorem zone_avail {m : Mem} {start : Nat} (hl : ρ.length = Γ.length) (h : ∀ c π, Reach m (Uses Γ ρ) c π → c < m.length) : Avail (zone m (Uses Γ ρ) start d) Γ ρ :=
  ⟨hl, fun i t mk v a b e π p c r h1 h2 => .inr (by
    have := Reach.var (m := m) (r := Uses Γ ρ) ⟨i, t, mk, a, b, e⟩ h1 h2
    exact ⟨h _ _ this, this⟩)⟩
theorem zone_closed {m : Mem} {r : V → Prop} (h : ∀ c π, Reach m r c π → c < m.length) : (zone m r m.length d).Closed m := by
  intro c π p z e c' q hc
  rcases z with z | ⟨_, z⟩
  · rw [look_out z] at e; simp at e
  · exact .inr ⟨h _ _ (.cell z e hc), .cell z e hc⟩

/-- Where both branches start. The dead cells have the names of those that the first branch makes, and the questions of the second one are numbered from where those
of the first one end, where they run one after the other. -/
def Mix.start (P : Prog) (W : World) (n d : Nat) (θ : List Nat) (ρ : List V) (a b : E) (s : St) : Mem × Mix :=
  let s1 := ((branch P n d θ ρ a).run P W s.note).2
  ((s1.mem.drop s.mem.length).map ({ · with v := none }), ⟨s.mem, [], [], s.asked, s1.asked, [], [], branch P n d θ ρ a, branch P n d θ ρ b⟩)

/-- **The order of the steps does not show.** In a checked program, from a state that is all right (`Inv`; and nothing lives in a region that has not begun: `homes`), let the
two branches of a `par` take their steps in any order σ. If both have come to their end, and the `par` where they run one after the other gives a value, then either has given
the same as there, the memory is the same, cell for cell, and the effects are the same but for the order of those of one branch among those of the other. -/
theorem par_mix (hW : W.Good P) (hn : W.Near P) (hL : W.Local) (hP : P.check = true) (n : Nat) {x : At} {s : St} {a b : E} {keep : Nat} {L : Option (List T)} {R : List T} {F : List String}
    {js ks zs : List Nat} (hx : Rel x θ d) (hk : keep ≤ Γ.length) (hl : ρ.length = Γ.length)
    (I : Inv P d (Fm θ Γ ρ K) s.mem G) (hh : ∀ (c : Nat) k, s.mem[c]? = some k → k.v.isSome → k.home ≤ d)
    (h : infer P x keep Γ L R F (.par js ks zs a b) = some (t, Γ')) (hr : (eval P W (n + 1) d θ ρ s (.par js ks zs a b)).1 = .ok v) (σ : List Bool) :
    let start := Mix.start P W n d θ ρ a b s
    let y := start.2.runs P W start.1 σ
    let e := (eval P W (n + 1) d θ ρ s (.par js ks zs a b)).2
    ∀ r1 r2, y.a = .done r1 → y.b = .done r2 → (∃ u, r1 = .ok u) ∧ r2 = .ok v ∧ y.base ++ (y.na ++ y.nb) = e.mem ∧ e.effs = (y.sb start.1).effs ++ (y.sa.effs ++ s.effs) := by
  intro start y e r1 r2 y1 y2
  have hD : P.D.Fine := by
    have h := hP
    simp only [Prog.check, Bool.and_eq_true] at h
    exact Decls.ok_fine h.1
  rw [infer] at h
  split at h
  case isFalse => simp at h
  next st =>
  rw [Bool.and_eq_true] at st
  obtain ⟨hs, ha⟩ := st
  split at h
  case h_2 => simp at h
  next Δ i1 =>
  split at h
  case h_2 => simp at h
  next Δ' i2 =>
  have kl : ∀ js zs, keep ≤ (seen P.D x.n js zs Γ).length := fun js zs => by rw [seen_len]; exact hk
  rw [seen_after ha (infer_same a i1 (kl _ _))] at i2
  have w := (stay_within hs).1
  -- the run, one after the other
  obtain ⟨u, s1, hs1, he, hv⟩ : ∃ u s1, (branch P n d θ ρ a).run P W s.note = (.ok u, s1) ∧ (branch P n d θ ρ b).run P W s1 = (.ok v, e) ∧ True := by
    have e1 : e = (eval P W (n + 1) d θ ρ s (.par js ks zs a b)).2 := rfl
    rw [branch_run]
    simp only [eval] at hr e1
    revert hr e1
    generalize eval P W n (d + 1) (θ ++ [d + 1]) ρ s.note a = q
    obtain ⟨r, q⟩ := q
    cases r <;> intro hr e1 <;> simp only [reduceCtorEq] at hr
    exact ⟨_, _, rfl, by rw [branch_run]; simp only at e1; rw [e1, ← hr], trivial⟩
  clear hv
  -- the zones of the two
  let ra := Uses (seen P.D x.n ks zs Γ) ρ
  let rb := Uses (seen P.D x.n js zs Γ) ρ
  have la : ∀ c π, Reach s.mem ra c π → c < s.mem.length := fun c π z => (reach_lives hD I (by rw [hx.len]; exact w) (by rw [hx.len]; exact z)).1
  have lb : ∀ c π, Reach s.mem rb c π → c < s.mem.length := fun c π z => (reach_lives hD I (by rw [hx.len]; exact w) (by rw [hx.len]; exact z)).1
  let A := zone s.mem ra s.mem.length d
  have LA : (branch P n d θ ρ a).Local A P W := branch_local hP hL rfl i1 (kl _ _) (zone_avail (by rw [seen_len]; exact hl) la)
  have oA : A.Old s.mem := ⟨Nat.le_refl _, fun c k _ e v => hh c k e v⟩
  have cA : A.Closed s.mem := zone_closed la
  let s0a : St := ⟨s.mem, s.asked, []⟩
  have KA : A.Ok ((branch P n d θ ρ a).run P W s0a) (.ok u, s1) s0a s.note := hs1 ▸ LA.run (s1 := s0a) (s2 := s.note) ⟨fun _ _ _ => rfl, rfl, rfl⟩ cA oA oA
  have still : ∀ {O : Zone} {js ks : List Nat} {e : E} {t : T} {Δ : Env} {v : V} (s0 : St), s0.did = [] → Inv P d (Fm θ Γ ρ K) s0.mem G → apart P.D Γ js ks zs = true →
      infer P { x with n := x.n + 1 } keep (seen P.D x.n ks zs Γ) none [] F e = some (t, Δ) → ((branch P n d θ ρ e).run P W s0).1 = .ok v → (branch P n d θ ρ e).Local O P W →
      O.Closed s0.mem → O.Old s0.mem → ∀ y ∈ (branch P n d θ ρ e).states P W s0, ∀ c π, Reach s0.mem (Uses (seen P.D x.n js zs Γ) ρ) c π → look y.mem c π = look s0.mem c π :=
    fun s0 h0 I ha i r l c o => branch_still hW hP n hn hx hk hl I hs ha i (by rw [branch_run] at r; exact r) h0 (l.states c o)
  have SA := still s0a rfl I ha i1 KA.res LA cA oA
  -- the first one leaves what the second one reaches
  have stay1 : ∀ c π, Reach s.mem rb c π → look s1.mem c π = look s.mem c π := fun c π z =>
    KA.stay ⟨fun _ _ _ => rfl, rfl, rfl⟩ fun q => SA _ (Tr.states_end _ _) c _ z.ext
  have hs1' : s1 = ((branch P n d θ ρ a).run P W s.note).2 := by rw [hs1]
  have ln1 : s.mem.length ≤ s1.mem.length := KA.old2.1
  let pad := start.1
  have hpad : pad = (s1.mem.drop s.mem.length).map ({ · with v := none }) := by simp only [pad, start, Mix.start, hs1]
  have hp : ∀ k ∈ pad, k.v = none := by rw [hpad]; intro k hk; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hk; rfl
  have fpad : pad.map frame = (s1.mem.drop s.mem.length).map frame := by rw [hpad, List.map_map]; rfl
  have lpad : s.mem.length + pad.length = s1.mem.length := by rw [hpad]; simp; omega
  have fs : s1.mem.map frame = (s.mem ++ pad).map frame := by
    rw [List.map_append, fpad, List.map_drop]
    have : (s1.mem.map frame).take s.mem.length = s.mem.map frame := by
      apply List.ext_getElem?
      intro c
      by_cases hc : c < s.mem.length
      · obtain ⟨k', h1, h2, _⟩ := KA.kept2.fr c _ (List.getElem?_eq_getElem hc)
        simp [List.getElem?_take, hc, h1, h2]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    rw [← this, List.take_append_drop]
  -- the second one, from the dead cells on
  let B : Zone := zone s.mem rb (s.mem.length + pad.length) d
  have LB : (branch P n d θ ρ b).Local B P W := branch_local hP hL rfl i2 (kl _ _) (zone_avail (by rw [seen_len]; exact hl) lb)
  let s0b : St := ⟨s.mem ++ pad, s1.asked, []⟩
  have oB : B.Old s0b.mem := ⟨by simp only [s0b, List.length_append]; exact Nat.le_refl _, fun c k hc e v => by
    by_cases h : c < s.mem.length
    · exact hh c k (by simp only [s0b] at e; rwa [List.getElem?_append_left h] at e) v
    · simp only [s0b] at e; rw [List.getElem?_append_right (by omega)] at e
      rw [hp k (List.mem_of_getElem? e)] at v; simp at v⟩
  have oB1 : B.Old s1.mem := ⟨Nat.le_of_eq lpad, fun c k _ e v => by
    rw [hs1', branch_run] at e
    simp only [St.leave, List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨k0, _, rfl⟩ := e
    split at v
    · simp at v
    · next h => rw [if_neg h]; show k0.home ≤ d; omega⟩
  have cB : B.Closed s0b.mem := by
    intro c π p z e c' q hc
    simp only [s0b] at e; rw [look_pad hp] at e
    rcases z with z | ⟨_, z⟩
    · rw [look_out (by omega)] at e; simp at e
    · exact .inr ⟨lb _ _ (.cell z e hc), .cell z e hc⟩
  have aB : B.Alike s0b s1 := ⟨fun c π z => by
    simp only [s0b]; rw [look_pad hp]
    rcases z with z | ⟨_, z⟩
    · rw [look_out (by omega), look_out (by omega)]
    · exact (stay1 _ _ z).symm, fs.symm, rfl⟩
  have KB : B.Ok ((branch P n d θ ρ b).run P W s0b) (.ok v, e) s0b s1 := he ▸ LB.run aB cB oB oB1
  have same : ∀ {r : V → Prop} {c π}, Reach s.mem r c π → Reach (s.mem ++ pad) r c π := fun h => by
    induction h with
    | var a b e => exact .var a b e
    | cell _ b e ih => exact .cell ih (by rw [look_pad hp]; exact b) e
  have SB := still s0b rfl (I.pad hp) (apart_symm ha) i2 KB.res LB cB oB
  -- the start of the mixture
  have on : start.2.On P W A B (Reach s.mem ra) (Reach s.mem rb) s0a.mem pad ((branch P n d θ ρ a).run P W s0a) ((branch P n d θ ρ b).run P W s0b) := by
    refine ⟨rfl, ⟨s0a, s0b, ?_, ?_, rfl, rfl⟩, fun _ _ _ _ _ => rfl⟩
    · have : start.2.sa = s0a := by simp [start, Mix.start, Mix.sa, s0a]
      rw [this]; exact ⟨⟨fun _ _ _ => rfl, rfl, rfl⟩, cA, oA, oA, LA, rfl, SA⟩
    · have : start.2.sb pad = s0b := by simp [start, Mix.start, Mix.sb, s0b, hs1]
      rw [this]; exact ⟨⟨fun _ _ _ => rfl, rfl, rfl⟩, cB, oB, oB, LB, rfl, fun y hy c π z => (SB y hy c π (same z)).trans (look_pad hp c π)⟩
  have za : ∀ c π, c < s.mem.length → A.Z c π → Reach s.mem ra c π := fun c π hc z => by
    rcases z with z | z
    · omega
    · exact z.2
  have zb : ∀ c π, c < s.mem.length → B.Z c π → Reach s.mem rb c π := fun c π hc z => by
    rcases z with z | z
    · omega
    · exact z.2
  have zc : ∀ c π, B.Z c π → c < s.mem.length ∨ s.mem.length + pad.length ≤ c := fun c π z => by
    rcases z with z | z
    · exact .inr z
    · exact .inl z.1
  have on := on.runs (fun _ _ _ h => h.ext) (fun _ _ _ h => h.ext) za zb hp σ
  obtain ⟨q1, q2, q3, q4⟩ := Mix.On.ends (s0 := s.note) (s0a := s0a) (s0b := s0b) on y1 y2 fpad zc (fun _ _ h => .inl h) (fun _ _ h => .inl h) KA KB rfl rfl
  exact ⟨⟨u, q1⟩, q2, q3, by rw [q4, effs_note]⟩
end

/-! ### Nothing lives in a region that has not begun -/

/-- What `par_mix` asks of the state besides `Inv`. A program begins with no memory, so by `homes` it holds all the way. -/
def Homes (d : Nat) (m : Mem) : Prop := ∀ (c : Nat) k, m[c]? = some k → k.v.isSome → k.home ≤ d

theorem Homes.new {s : St} (h : Homes d s.mem) (hr : r ≤ d) : Homes d (s.new r t v).2.mem := by
  intro c k e a
  simp only [St.new] at e
  by_cases hc : c < s.mem.length
  · rw [List.getElem?_append_left hc] at e; exact h c k e a
  · rw [List.getElem?_append_right (by omega)] at e
    have := List.mem_of_getElem? e
    simp only [List.mem_singleton] at this; subst this; exact hr
theorem Homes.put {s s' : St} (h : Homes d s.mem) (e : s.put c p x = some s') : Homes d s'.mem := by
  simp only [St.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨k, h1, v, h2, w, _, rfl⟩ := e
  intro c' k' e a
  simp only [List.getElem?_set] at e
  split at e
  · next e' =>
    subst e'
    split at e <;> simp at e
    subst e; exact h c k h1 (by rw [h2]; rfl)
  · exact h c' k' e a
theorem Homes.free {s : St} (h : Homes d s.mem) : Homes d (s.free c).mem := by
  intro c' k e a
  simp only [St.free, List.getElem?_modify, Option.map_eq_map, Option.map_eq_some_iff] at e
  obtain ⟨k0, h1, rfl⟩ := e
  split at a
  · simp at a
  · next hc => rw [if_neg hc]; exact h c' k0 h1 a
theorem Homes.leave {s : St} (h : Homes (d + 1) s.mem) : Homes d (s.leave (d + 1)).mem := by
  intro c k e a
  simp only [St.leave, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨k0, _, rfl⟩ := e
  split at a
  · simp at a
  · next hc => rw [if_neg hc]; omega
theorem Homes.up (h : Homes d m) : Homes (d + 1) m := fun c k e a => Nat.le_succ_of_le (h c k e a)
theorem Homes.freeAll {D : Decls} : ∀ {n l s r}, Homes d s.mem → freeAll D n l s = some r → Homes d r.2.mem := by
  intro n
  induction n with
  | zero => intro l s r _ e; simp [Ki.Own.freeAll] at e
  | succ n ih =>
    intro l s r h e
    cases l with
    | nil => simp only [Ki.Own.freeAll, Option.some.injEq] at e; subst e; exact h
    | cons x l =>
      obtain ⟨t, v⟩ := x
      simp only [Ki.Own.freeAll] at e
      repeat' split at e
      all_goals first
        | exact ih h e
        | exact ih h.free e
        | (simp only [Option.some.injEq] at e; subst e; exact h)
/-- The zone of all there is. -/
def all : Zone := ⟨fun _ _ => True, 0, 0, fun _ _ _ h => h, fun _ _ _ => trivial⟩

theorem Homes.leaf (hL : W.Local) {s : St} (h : Homes d s.mem) (hθ : ∀ r ∈ θ, r ≤ d) (l : Leaf) : Homes d (leaf P W θ n ρ s l).2.mem := by
  cases l <;> simp only [Ki.Own.leaf]
  case prim k js t =>
    split
    · next vs _ =>
      have := hL all s.asked k vs t s.mem s.mem rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
      revert this
      cases W s.asked k vs t s.mem with
      | none => exact fun _ => h
      | some x =>
        obtain ⟨v, l⟩ := x
        rintro ⟨_, _, _, e, _, _, K, _⟩
        have h' : Homes d (left s.mem l) := by
          intro c k' e' a
          have hc : c < s.mem.length := by have := (List.getElem?_eq_some_iff.1 e').1; simp [left] at this; omega
          obtain ⟨k1, h1, h2, h3⟩ := K.fr c _ (List.getElem?_eq_getElem hc)
          rw [e'] at h1; cases h1
          simp only [frame, Prod.mk.injEq] at h2
          rw [h2.1]; exact h c _ (List.getElem?_eq_getElem hc) (h3 a)
        simp only
        cases t.fresh with
        | none => exact h'
        | some y => exact Homes.new (s := { s with mem := left s.mem l, asked := s.asked + 1 }) h' (rg_le hθ _)
    · exact h
  case drop t i =>
    split
    · cases e : Ki.Own.freeAll P.D n [(t.sub θ, _)] s with
      | none => exact h
      | some r => exact h.freeAll e
    · exact h
  all_goals (repeat' split) <;> first
    | exact h
    | exact h.new (rg_le hθ _)
    | exact h.new (Nat.zero_le _)
    | exact h.free
    | exact h.free.new (Nat.zero_le _)
    | (next e => exact h.put e)
    | (next e _ => exact h.put e)
    | (next _ e => exact h.put e)

theorem homes (hL : W.Local) : ∀ n,
    (∀ d θ ρ s e, (∀ r ∈ θ, r ≤ d) → Homes d s.mem → Homes d (eval P W n d θ ρ s e).2.mem) ∧
    (∀ d θ ρ s vs b, (∀ r ∈ θ, r ≤ d) → Homes d s.mem → Homes d (rounds P W n d θ ρ s vs b).2.mem) ∧
    (∀ d s f rs vs, (∀ r ∈ rs, r ≤ d) → Homes d s.mem → Homes d (run P W n d s f rs vs).2.mem) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ _ h => by simpa [eval] using h, fun _ _ _ _ _ _ _ h => by simpa [rounds] using h, fun _ _ _ _ _ _ h => by simpa [run] using h⟩
  | succ n ih =>
    obtain ⟨ev, ro, ru⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro d θ ρ s e hθ h
      have h : Homes d s.note.mem := h
      have deep : ∀ r ∈ θ ++ [d + 1], r ≤ d + 1 := fun r hr => by
        rcases List.mem_append.1 hr with hr | hr
        · exact Nat.le_succ_of_le (hθ r hr)
        · simp at hr; omega
      have regs : ∀ rs : List Nat, ∀ r ∈ rs.map (rg θ), r ≤ d := fun rs r hr => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr; exact rg_le hθ x
      have out : ∀ ρ s e, Homes d s.mem → Homes d ((eval P W n (d + 1) (θ ++ [d + 1]) ρ s e).2.leave (d + 1)).mem := fun ρ s e h => (ev _ _ ρ s e deep h.up).leave
      cases e with
      | leaf l => simp only [eval]; exact Homes.leaf hL (s := { s.note with did := l.notes s.note.mem.length ++ s.note.did }) h hθ l
      | bind a b =>
        have := ev d θ ρ s.note a hθ h
        simp only [eval]; split
        · next e => rw [e] at this; exact ev _ _ _ _ _ hθ this
        · exact this
      | «try» t a b =>
        have := ev d θ ρ s.note a hθ h
        simp only [eval]; split
        · next e => rw [e] at this; split
                    · exact ev _ _ _ _ _ hθ this
                    · exact this
        · exact this
      | region b => simp only [eval]; exact out _ _ _ h
      | borrow u i b => simp only [eval]; split
                        · exact out _ _ _ h
                        · exact h
      | par js ks zs a b =>
        have := out ρ s.note a h
        simp only [eval]; split
        · next e => rw [e] at this; exact out _ _ _ this
        · next e => rw [e] at this; exact this
      | sw u k i arms e t =>
        cases u <;> simp only [eval] <;> (repeat' split) <;> first | exact h | exact ev _ _ _ _ _ hθ h
      | _ => simp only [eval] <;> (repeat' split) <;> first | exact h | exact ev _ _ _ _ _ hθ h | exact ro _ _ _ _ _ _ hθ h | exact ru _ _ _ _ _ (regs _) h
    · intro d θ ρ s vs b hθ h
      have := ev d θ (vs ++ ρ) s b hθ h
      simp only [rounds]; split
      · next e => rw [e] at this; split
                  · exact ro _ _ _ _ _ _ hθ this
                  · exact this
      · exact this
    · intro d s f rs vs hr h
      simp only [run]; split
      · next g _ =>
        have := ev d rs vs s g.body hr h
        split
        · split
          · next e => rw [e] at this; exact this
          · exact this
        · exact h
      · exact h
end Ki.Own
