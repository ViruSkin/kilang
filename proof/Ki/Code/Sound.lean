import Ki.Code.Ops
import Ki.Code.Runs
/-! What `checkCode` takes is right: the machine code of each function does what the function does. -/
namespace Ki.Code
open Ki

variable {C : Ctx} {B : Base} {ρ : Names} {σ : Sym} {s : State} {m : Mem}

/-- The machine is at the head of the loop L, whose variables hold the words ws. -/
def AtHead (B : Base) (L : Loop) (ρ : Names) (t : State) (m : Mem) (ws : List W) : Prop :=
  ∃ ρ', Agree L.n ρ ρ' ∧ Are ρ' L.σ.n (fresh L.ts L.n) ws ∧ Rep B ρ' L.σ t m

/-- The registers 16 to 21 hold what they held at the entry of the function, where they have the names 4 to 9. -/
def Saved (ρ : Names) (t : State) : Prop := ∀ r : Reg, 16 ≤ r.val → r.val ≤ 21 → t.r r = ρ (r.val - 12)

/-- What the machine does from s on, where the program ends with the error e: it leaves the function, or goes to the `try` around. -/
def Thrown (C : Ctx) (B : Base) (H : Hand) (ρ : Names) (s : State) (e a h : W) (m : Mem) : Prop :=
  To C.code B.k s fun t => e ≠ 0 ∧ match H with
    | .fn r => r = true ∧ t.pc = (ρ 1).toNat ∧ t.r 4 = B.sp + BitVec.ofInt 64 (pad C.link) ∧ (t.r 5 = ρ 2 ∧ Saved ρ t) ∧ t.r 3 = e ∧ t.r 14 = a ∧ t.r 15 = h ∧
      (∀ x : W, B.sp.toNat ≤ x.toNat → x.toNat < B.k.top → t.mem x = B.m0 x) ∧
      (∀ x : W, ¬ (B.k.lim ≤ x.toNat ∧ x.toNat < B.k.top) → t.mem x = m x) ∧ t.mem.io = m.io
    | .catch l => AtHead B l ρ t m [e, a, h]

/-- What the machine does from s on, where the program comes to the result: r is what `walk` tells of the end. -/
def Done (C : Ctx) (B : Base) (H : Hand) (L : Option Loop) (ρ : Names) (n : Nat) (s : State) (r : Option (List Tm × Sym)) : Res → Prop
  | .fuel | .wrong => True
  | .stuck => Faults C.code B.k s
  | .stop => Faults C.code B.k s ∨ Traps C.code B.k s
  | .val ws m => To C.code B.k s fun t => ∃ vs τ ρ', r = some (vs, τ) ∧ n ≤ τ.n ∧ Agree n ρ ρ' ∧ Rep B ρ' τ t m ∧ Are ρ' τ.n vs ws
  | .err e a h m => Thrown C B H ρ s e a h m
  | .recur ws m => To C.code B.k s fun t => ∃ L', L = some L' ∧ (ws.length = L'.ts.length ∧ canons L'.ts ws = ws) ∧ AtHead B L' ρ t m ws

variable {H : Hand} {L : Option Loop} {n : Nat} {r : Option (List Tm × Sym)} {res : Res}

theorem Done.fault (h : Faults C.code B.k s) : Done C B H L ρ n s r res := by
  cases res <;> simp only [Done, Thrown, To]
  case stop => exact .inl h
  case stuck => exact h
  case val => exact .inl h
  case recur => exact .inl h
  case err => exact .inl h

theorem Done.go {t : State} (h : Go C.code B.k s t) (g : Done C B H L ρ n t r res) : Done C B H L ρ n s r res := by
  cases res <;> simp only [Done] at g ⊢
  case stop => exact g.imp (·.from h) (·.from h)
  case stuck => exact g.from h
  case val => exact (show To C.code B.k s (· = t) from .inr ⟨t, h, rfl⟩).bind fun u hu => hu ▸ g
  case recur => exact (show To C.code B.k s (· = t) from .inr ⟨t, h, rfl⟩).bind fun u hu => hu ▸ g
  case err => exact (show To C.code B.k s (· = t) from .inr ⟨t, h, rfl⟩).bind fun u hu => hu ▸ g

theorem Done.bind {P : State → Prop} (h : To C.code B.k s P) (g : ∀ t, P t → Done C B H L ρ n t r res) : Done C B H L ρ n s r res := by
  rcases h with h | ⟨t, h1, h2⟩
  · exact .fault h
  · exact (g t h2).go h1

/-- What an error needs to know where it goes has names below n. -/
def Hand.below (n : Nat) : Hand → Prop
  | .fn _ => 10 ≤ n
  | .catch l => l.n ≤ n

theorem Thrown.names {ρ1 : Names} {e a h : W} (ag : Agree n ρ ρ1) (hH : H.below n) (g : Thrown C B H ρ1 s e a h m) : Thrown C B H ρ s e a h m := by
  refine To.mono g fun t => ?_
  cases H with
  | fn r =>
    simp only [Hand.below] at hH
    rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨h0, h1, by rw [ag 1 (by omega)]; exact h2, h3, ⟨by rw [ag 2 (by omega)]; exact h4.1, fun r r1 r2 => by rw [ag _ (by omega)]; exact h4.2 r r1 r2⟩, h5⟩
  | «catch» l =>
    rintro ⟨h0, ρ', h2, h3⟩
    exact ⟨h0, ρ', (ag.le hH).trans h2 (Nat.le_refl _), h3⟩

/-- More names, and what is told of those below n stays. -/
theorem Done.names {ρ1 : Names} {n1 : Nat} (ag : Agree n ρ ρ1) (hn : n ≤ n1) (hL : ∀ L', L = some L' → L'.n ≤ n) (hH : H.below n)
    (g : Done C B H L ρ1 n1 s r res) : Done C B H L ρ n s r res := by
  cases res <;> simp only [Done] at g ⊢ <;> try exact g
  case err => exact Thrown.names ag hH g
  case val =>
    refine g.mono fun t => ?_
    rintro ⟨vs, τ, ρ', h1, h2, h3, h4⟩
    exact ⟨vs, τ, ρ', h1, by omega, ag.trans (h3.le hn) (Nat.le_refl _), h4⟩
  case recur =>
    refine g.mono fun t => ?_
    rintro ⟨L', h1, h0, ρ', h2, h3⟩
    have := hL L' h1
    exact ⟨L', h1, h0, ρ', (ag.le this).trans h2 (Nat.le_refl _), h3⟩

theorem Done.any {r' : Option (List Tm × Sym)} (g : Done C B H L ρ n s none res) : Done C B H L ρ n s r' res := by
  cases res <;> simp only [Done] at g ⊢ <;> try exact g
  refine g.mono fun t => ?_
  rintro ⟨vs, τ, ρ', h1, _⟩; exact absurd h1 (by simp)

theorem Done.outer {L' : Option Loop} (g : Done C B H none ρ n s r res) : Done C B H L' ρ n s r res := by
  cases res <;> simp only [Done] at g ⊢ <;> try exact g
  refine g.mono fun t => ?_
  rintro ⟨_, h1, _⟩; exact absurd h1 (by simp)

theorem Done.val {ws : List W} {vs : List Tm} {τ : Sym} {ρ' : Names} (hn : n ≤ τ.n) (ag : Agree n ρ ρ') (h : Rep B ρ' τ s m) (hv : Are ρ' τ.n vs ws) :
    Done C B H L ρ n s (some (vs, τ)) (.val ws m) := .now ⟨vs, τ, ρ', rfl, hn, ag, h, hv⟩

/-! ### Atoms -/

theorem Are.length {ts : List Tm} {ws : List W} (h : Are ρ n ts ws) : ts.length = ws.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Are.get {ts : List Tm} {ws : List W} (h : Are ρ n ts ws) : ∀ {i : Nat} {t : Tm}, ts[i]? = some t → ∃ w, ws[i]? = some w ∧ Is ρ n t w := by
  induction h with
  | nil => intro i t e; simp at e
  | cons h1 _ ih =>
    intro i t e
    cases i with
    | zero => simp at e; subst e; exact ⟨_, rfl, h1⟩
    | succ i => simpa using ih (by simpa using e)

theorem Are.append {ts us : List Tm} {ws xs : List W} (h : Are ρ n ts ws) (g : Are ρ n us xs) : Are ρ n (ts ++ us) (ws ++ xs) := by
  induction h with
  | nil => exact g
  | cons h1 _ ih => exact .cons h1 ih

theorem Are.of {ts : List Tm} {ws : List W} (hl : ts.length = ws.length) (h : ∀ (i : Nat) (t : Tm) (w : W), ts[i]? = some t → ws[i]? = some w → Is ρ n t w) : Are ρ n ts ws := by
  induction ts generalizing ws with
  | nil => cases ws with | nil => exact .nil | cons => simp at hl
  | cons t ts ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      refine .cons (h 0 t w rfl rfl) (ih (by simpa using hl) fun i t' w' h1 h2 => h (i + 1) t' w' (by simpa using h1) (by simpa using h2))

theorem atom_is {env : List Tm} {ew : List W} (h : Are ρ n env ew) {a : Atom} {t : Tm} (e : atomT env a = some t) : Is ρ n t (a.eval ew) := by
  cases a with
  | lit w => cases e; exact Is.lit _
  | var i =>
    have ⟨w, h1, h2⟩ := h.get e
    simp only [Atom.eval, look, h1, Option.getD_some]; exact h2

theorem atoms_are {env : List Tm} {ew : List W} (h : Are ρ n env ew) : ∀ {as : List Atom} {ts : List Tm}, as.mapM (atomT env) = some ts →
    Are ρ n ts (as.map (Atom.eval ew))
  | [], ts, e => by simp at e; subst e; exact .nil
  | a :: as, ts, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨t, h1, us, h2, h3⟩ := e; subst h3
    exact .cons (atom_is h h1) (atoms_are h h2)

theorem canonAll_ok {F : List Fact} (hF : FactsOk ρ n F) {ts : List IntTy} {vs : List Tm} {ws : List W} (h : Are ρ n vs ws) (e : canonAll F ts vs = true) :
    ws.length = ts.length ∧ canons ts ws = ws ∧ (∀ t ∈ ts, t.good) := by
  unfold canonAll at e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨h1, h2⟩, h3⟩ := e
  have g : ∀ t ∈ ts, t.good := fun t ht => fine_good (List.all_eq_true.1 h2 t ht)
  refine ⟨by rw [← h.length]; exact h1.symm, ?_, g⟩
  clear h2
  induction h generalizing ts with
  | nil => cases ts <;> rfl
  | cons ha _ ih =>
    cases ts with
    | nil => simp at h1
    | cons t ts =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h3
      simp only [canons, List.zipWith_cons_cons]
      rw [ha.canon hF (g t (by simp)) h3.1]
      congr 1
      exact ih h3.2 (by simpa using h1) (fun t ht => g t (by simp [ht]))

theorem fresh_get (ts : List IntTy) (n i : Nat) : (fresh ts n)[i]? = ts[i]?.map fun t => .sym (n + i) t := by
  simp only [fresh, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  cases ts[i]? <;> simp

theorem fresh_length (ts : List IntTy) (n : Nat) : (fresh ts n).length = ts.length := by simp [fresh]

theorem canons_get {ts : List IntTy} {ws : List W} (h : canons ts ws = ws) {i : Nat} {t : IntTy} {w : W} (h1 : ts[i]? = some t) (h2 : ws[i]? = some w) : t.canon w = w := by
  have := congrArg (·[i]?) h
  simpa [canons, List.getElem?_zipWith, h1, h2] using this

/-- New names for words. -/
def named (ρ : Names) (n : Nat) (ws : List W) : Names := fun i => if i < n then ρ i else ws.getD (i - n) 0

theorem named_agree (ρ : Names) (n : Nat) (ws : List W) : Agree n ρ (named ρ n ws) := by intro i hi; simp [named, hi]

theorem fresh_are {ts : List IntTy} {ws : List W} (hl : ws.length = ts.length) (hc : canons ts ws = ws) (hg : ∀ t ∈ ts, t.good) {N : Nat} (hN : n + ts.length ≤ N) :
    Are (named ρ n ws) N (fresh ts n) ws := by
  refine .of (by rw [fresh_length, hl]) fun i t w h1 h2 => ?_
  rw [fresh_get, Option.map_eq_some_iff] at h1
  obtain ⟨u, h3, h4⟩ := h1; subst h4
  have hi : i < ts.length := (List.getElem?_eq_some_iff.1 h3).1
  have e : named ρ n ws (n + i) = w := by simp only [named, show ¬ n + i < n by omega, ite_false, show n + i - n = i by omega, List.getD_eq_getElem?_getD, h2, Option.getD_some]
  exact ⟨⟨by omega, hg u (List.mem_of_getElem? h3), by rw [e]; exact canons_get hc h3 h2⟩, e⟩

/-! ### Loops -/

/-- What holds of the head of a loop in whatever round. -/
structure LoopOk (B : Base) (ρ : Names) (L : Loop) : Prop where
  n0 : 0 < L.n
  n : L.σ.n = L.n + L.ts.length
  good : ∀ t ∈ L.ts, t.good
  facts : FactsOk ρ L.n L.σ.facts
  low0 : L.σ.low ≤ 0
  low : (B.k.lim : Int) ≤ B.sp.toNat + L.σ.low
  byte : L.σ.byte = none

theorem LoopOk.names {ρ1 : Names} {l : Loop} (h : LoopOk B ρ l) (ag : Agree l.n ρ ρ1) : LoopOk B ρ1 l :=
  { h with facts := ag.facts (Nat.le_refl _) h.facts }

theorem old_ok {k : Nat} : ∀ {t : Tm}, t.ok ρ n → t.old k = true → t.ok ρ k
  | .sym i t, h, e => ⟨by simpa [Tm.old] using e, h.2⟩
  | .lit _, _, _ => trivial
  | .bin _ a b, h, e | .cc _ _ a b, h, e => by
    simp only [Tm.old, Bool.and_eq_true] at e; exact ⟨old_ok h.1 e.1, old_ok h.2 e.2⟩
  | .ext _ a, h, e => ⟨h.1, old_ok h.2 e⟩

theorem same_ok {l : Loop} (hl : LoopOk B ρ l) (hn : l.n ≤ n) {vs : List Tm} {ws : List W} (hv : Are ρ n vs ws) (hw : ws.length = l.ts.length)
    (hc : canons l.ts ws = ws) {want : Tm} {h' : Option Tm} (e : l.same vs want h' = true) :
    ∃ t, h' = some t ∧ ∀ w, Is ρ n t w → Is (named ρ l.n ws) l.σ.n want w := by
  have ag := named_agree ρ l.n ws
  have N := hl.n
  unfold Loop.same at e
  split at e
  · rename_i i t
    split at e
    · rename_i hi
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨⟨e1, e2⟩, e3⟩ := e
      rw [Option.isSome_iff_exists] at e2
      obtain ⟨u, e2⟩ := e2
      refine ⟨u, e2, fun w hu => ?_⟩
      rw [e2] at e1
      have ⟨w', g1, g2⟩ := hv.get e1
      have : w' = w := g2.2.symm.trans hu.2
      subst this
      have hlt : i - l.n < l.ts.length := (List.getElem?_eq_some_iff.1 e3).1
      have ev : named ρ l.n ws i = w' := by simp [named, show ¬ i < l.n by omega, g1]
      exact ⟨⟨by omega, hl.good t (List.mem_of_getElem? e3), by rw [ev]; exact canons_get hc e3 g1⟩, ev⟩
    · rename_i hi
      simp only [beq_iff_eq] at e
      refine ⟨_, e, fun w hu => ?_⟩
      exact ag.is (by omega) ⟨⟨by omega, hu.1.2⟩, hu.2⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at e
    refine ⟨_, e.2, fun w hu => ?_⟩
    exact ag.is (by omega) ⟨old_ok hu.1 e.1, hu.2⟩

set_option linter.unusedVariables false in
theorem suits_ok {l : Loop} (hl : LoopOk B ρ l) (hn : l.n ≤ σ.n) (h : Rep B ρ σ s m) {vs : List Tm} {ws : List W} (hv : Are ρ σ.n vs ws)
    (hw : ws.length = l.ts.length) (hc : canons l.ts ws = ws) (e : l.suits σ vs = true) : AtHead B l ρ s m ws := by
  unfold Loop.suits at e
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at e
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
  have ag := named_agree ρ l.n ws
  refine ⟨named ρ l.n ws, ag, fresh_are hw hc hl.good (by rw [hl.n]; exact Nat.le_refl _), ?_⟩
  exact {
    pc := h.pc.trans e1
    sp := by rw [← ag 0 hl.n0]; exact h.sp
    n0 := by have := hl.n; have := hl.n0; omega
    regs := by
      intro r t hr
      have := e3 r (List.mem_finRange r)
      simp only [hr] at this
      have ⟨u, g1, g2⟩ := same_ok hl hn hv hw hc this
      exact g2 _ (h.regs r u g1)
    fl := by intro k x y hf; rw [Option.isNone_iff_eq_none] at e2; rw [e2] at hf; exact absurd hf (by simp)
    frame := by
      intro o t ho
      have ⟨u, g1, g2⟩ := same_ok hl hn hv hw hc (e4 (o, t) ho)
      have ⟨g3, g4⟩ := h.slot g1
      exact ⟨g3, g2 _ g4⟩
    low0 := hl.low0
    low := hl.low
    facts := ag.facts (by have := hl.n; omega) hl.facts
    byte := by intro _ _ hb; rw [hl.byte] at hb; exact absurd hb (by simp)
    out := h.out
    above := h.above
    io := h.io }

/-- What is known of the `try` around. -/
def HandOk (B : Base) (ρ : Names) (n : Nat) (H : Hand) : Prop := H.below n ∧ ∀ l, H = .catch l → LoopOk B ρ l

theorem HandOk.names {ρ1 : Names} {n1 : Nat} (h : HandOk B ρ n H) (ag : Agree n ρ ρ1) (hn : n ≤ n1) : HandOk B ρ1 n1 H := by
  refine ⟨?_, fun l e => ?_⟩
  · have := h.1; cases H <;> simp only [Hand.below] at this ⊢ <;> omega
  · have g := h.1; subst e; exact (h.2 l rfl).names (ag.le g)

/-! ### Checks -/

/-- After a check that holds where p is true: τ, or the machine stops. -/
def Checked (C : Ctx) (B : Base) (ρ : Names) (σ τ : Sym) (s : State) (m : Mem) (p : Bool) : Prop :=
  σ.n ≤ τ.n ∧ (p = false → Faults C.code B.k s ∨ Traps C.code B.k s) ∧
  (p = true → To C.code B.k s fun t => ∃ ρ', Agree σ.n ρ ρ' ∧ Rep B ρ' τ t m)

theorem Checked.now (h : Rep B ρ σ s m) : Checked C B ρ σ σ s m true :=
  ⟨Nat.le_refl _, (by simp), fun _ => .now ⟨ρ, .refl _ _, h⟩⟩

theorem guard_checked {ok : Tm → Bool} {τ : Sym} (h : Rep B ρ σ s m) (e : guardAt C ok σ = some τ) {p : Bool}
    (hp : ∀ c, ok c = true → Is ρ σ.n c (bit p)) : Checked C B ρ σ τ s m p := by
  have hn := guardAt_n e
  refine ⟨by omega, ?_⟩
  rcases guardAt_ok h e with g | ⟨c, b, h1, h2, h3⟩
  · exact ⟨fun _ => .inl g, fun _ => .inl g⟩
  · have : bit b = bit p := h2.2.symm.trans (hp c h1).2
    have : b = p := by cases b <;> cases p <;> simp [bit] at this ⊢
    subst this
    cases b with
    | true => simp only [ite_true] at h3; obtain ⟨t, g1, g2⟩ := h3; exact ⟨by simp, fun _ => .inr ⟨t, g1, ρ, .refl _ _, g2⟩⟩
    | false => simp only [Bool.false_eq_true, ite_false] at h3; exact ⟨fun _ => h3, by simp⟩

theorem mkCc_facts {F G : List Fact} {c : Cc} {k : Fk} {a b : Tm} : mkCc F c k a b = mkCc G c k a b := rfl

theorem tdiv_abs (x y : Int) (hy : y ≠ 0) : (x.tdiv y).natAbs ≤ x.natAbs ∧ (y ≠ 1 → y ≠ -1 → 2 * (x.tdiv y).natAbs ≤ x.natAbs) := by
  rw [Int.natAbs_tdiv]
  refine ⟨Nat.div_le_self _ _, fun h1 h2 => ?_⟩
  have : 2 ≤ y.natAbs := by omega
  have : x.natAbs / y.natAbs ≤ x.natAbs / 2 := Nat.div_le_div_left this (by decide)
  show 2 * (x.natAbs / y.natAbs) ≤ _
  omega

theorem divs_ok {t : IntTy} {u v : W} {x y : Int} (hs : t.signed = true) (hx : Num t u x) (hy : Num t v y) :
    Op.fails .div t x y = (v == 0 || (v == -1 && decide (x = t.lo))) := by
  have x1 := hx.lo; have x2 := hx.hi
  have b : t.hi = -t.lo - 1 := by simp only [IntTy.lo, IntTy.hi, hs, ite_true]; omega
  have i := hy.int hs
  have v0 : v = 0 ↔ y = 0 := by rw [← i, ← BitVec.toInt_inj]; rfl
  have v1 : v = -1 ↔ y = -1 := by rw [← i, ← BitVec.toInt_inj]; rfl
  rw [Bool.eq_iff_iff]
  simp only [Op.fails, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true, v0, v1]
  rw [← Bool.not_eq_true, has_iff]
  by_cases h0 : y = 0
  · simp [h0]
  · simp only [h0, false_or]
    by_cases h1 : y = -1
    · subst h1
      rw [show x.tdiv (-1) = -x by rw [Int.tdiv_neg, Int.tdiv_one]]
      omega
    · by_cases h2 : y = 1
      · subst h2; rw [Int.tdiv_one]; omega
      · have := (tdiv_abs x y h0).2 h2 h1
        omega

theorem least_is {F : List Fact} {t : IntTy} (hs : t.signed = true) (hF : FactsOk ρ n F) {a : Tm} {u : W} (ha : Is ρ n a u) {x : Int} (hx : Num t u x) :
    Is ρ n (mkCc F .no .sub (if t.top < 63 then mkBin F .shl a (.lit (BitVec.ofNat 64 (63 - t.top))) else a) (.lit 1)) (bit (!decide (x = t.lo))) := by
  have x1 := hx.lo; have x2 := hx.hi
  have key : ∀ {b : Tm} {w : W}, Is ρ n b w → (w.toInt = -(2 ^ 63) ↔ x = t.lo) → Is ρ n (mkCc F .no .sub b (.lit 1)) (bit (!decide (x = t.lo))) := by
    intro b w hb hw
    refine hb.cc (Is.lit _) ?_
    simp only [Cc.holds, Fk.flags, Flags.sub, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not]
    rw [← hw, BitVec.toInt_sub, show (1 : W).toInt = 1 from rfl]
    have h1 := BitVec.toInt_lt (x := w); have h2 := BitVec.le_toInt (x := w)
    simp only [Int.bmod]; omega
  split
  · rename_i h
    refine key (mkBin_is hF .shl ha (Is.lit _)) ?_
    have e : Bin.run .shl u (BitVec.ofNat 64 (63 - t.top)) = BitVec.ofInt 64 (x * 2 ^ (63 - t.top)) := by
      simp only [Bin.run, Sh.run, BitVec.toNat_ofNat]
      rw [show (63 - t.top) % 2 ^ 64 % 64 = 63 - t.top by omega]; exact shl_word hx.mod _
    rw [e, word_toInt]
    obtain ⟨top, s⟩ := t
    simp only at hs; subst hs
    rcases hx.good with g | g | g | g | g <;> simp only at g <;> subst g <;>
      simp only [IntTy.lo, IntTy.hi, ite_true, Int.bmod, Nat.reduceSub, Int.reducePow] at x1 x2 ⊢ <;> omega
  · rename_i h
    have h63 : t.top = 63 := by have := good_top hx.good; omega
    refine key ha ?_
    rw [hx.int hs]; simp [IntTy.lo, hs, h63]

theorem one_more {F : List Fact} {b : Tm} {v : W} (hb : Is ρ n b v) : Is ρ n (mkCc F .ne .add b (.lit 1)) (bit (v != -1)) := by
  refine hb.cc (Is.lit _) ?_
  simp only [Cc.holds, Fk.flags, Flags.add, Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, ne_eq]
  refine not_congr ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  have h1 := congrArg BitVec.toNat h
  have h2 := v.isLt
  rw [BitVec.toNat_add] at h1
  apply BitVec.eq_of_toNat_eq
  have e1 : (1 : W).toNat = 1 := rfl
  have e2 : (0 : W).toNat = 0 := rfl
  have e3 : (-1 : W).toNat = 2 ^ 64 - 1 := rfl
  omega

theorem guardDivs_ok {t : IntTy} (hs : t.signed = true) (h : Rep B ρ σ s m) {a b : Tm} {u v : W} (ha : Is ρ σ.n a u) (hb : Is ρ σ.n b v) {x y : Int}
    (hx : Num t u x) (hy : Num t v y) {τ : Sym} (e : guardDivs C t a b σ = some τ) : Checked C B ρ σ τ s m (!Op.fails .div t x y) := by
  rw [divs_ok hs hx hy]
  unfold guardDivs at e
  split at e
  · exact absurd e (by simp)
  · rename_i σ1 e1
    have n1 := guardAt_n e1
    have c1 := guard_checked h e1 (p := v != 0) (by intro c hc; simp only [decide_eq_true_eq] at hc; subst hc; exact truthy_is hb)
    split at e
    · rename_i c yes no hev
      have nev := runEv_n far hev
      simp only [Ev.names] at nev
      split at e
      · rename_i hc
        simp only at e
        split at e
        · exact absurd e (by simp)
        · rename_i no' e2
          have n2 := guardAt_n e2
          rw [Option.map_eq_some_iff] at e
          obtain ⟨⟨vs, τ'⟩, e3, e4⟩ := e
          simp only at e4; subst e4
          have ⟨m1, m2⟩ := meet_ok (B := B) e3
          have hτ : no'.n ≤ τ'.n := (meet_ok.merge_n' e3).2
          refine ⟨by omega, ?_, ?_⟩
          · intro hf
            by_cases hv : v = 0
            · exact c1.2.1 (by simp [hv])
            · have hf : v = -1 ∧ x = t.lo := by
                rw [Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
                exact hf.resolve_left hv
              have := c1.2.2 (by simpa using hv)
              rcases this with g | ⟨t1, g1, ρ1, g2, g3⟩
              · exact .inl g
              · have hb1 := g2.is (Nat.le_of_eq n1.symm) hb
                have ha1 := g2.is (Nat.le_of_eq n1.symm) ha
                rcases runEv_ok far g3 hev with g | ⟨t2, g4, bb, t3, g5, g6, g7⟩
                · exact .inl (g.from g1)
                · subst hc
                  have := g5.2.symm.trans (one_more (F := σ1.facts) hb1).2
                  have : bb = false := by rw [hf.1] at this; cases bb <;> simp [bit] at this ⊢
                  subst this
                  simp only [Bool.false_eq_true, ite_false] at g7
                  have c2 := guard_checked g7 e2 (p := !decide (x = t.lo)) (by
                    intro c hc; simp only [decide_eq_true_eq] at hc; subst hc
                    rw [nev.2]; exact least_is hs (g2.facts (Nat.le_of_eq n1.symm) h.facts) ha1 hx)
                  have go := g1.trans (g4.trans (.one g6))
                  exact (c2.2.1 (by simp [hf.2])).imp (·.from go) (·.from go)
          · intro hf
            have hv : v ≠ 0 := by intro e; simp [e] at hf
            refine (c1.2.2 (by simpa using hv)).bind ?_
            rintro t1 ⟨ρ1, g2, g3⟩
            have hb1 := g2.is (Nat.le_of_eq n1.symm) hb
            have ha1 := g2.is (Nat.le_of_eq n1.symm) ha
            refine (runEv_ok far g3 hev).bind ?_
            rintro t2 ⟨bb, t3, g5, g6, g7⟩
            refine .next g6 ?_
            cases bb with
            | true =>
              simp only [ite_true] at g7
              refine (m1 g7 .nil).2.mono ?_
              rintro t4 ⟨ρ2, g8, g9, _⟩
              exact ⟨ρ2, g2.trans (g8.le (by omega)) (Nat.le_refl _), g9⟩
            | false =>
              simp only [Bool.false_eq_true, ite_false] at g7
              have hm : v = -1 := by
                subst hc
                have := g5.2.symm.trans (one_more (F := σ1.facts) hb1).2
                by_cases h : v = -1
                · exact h
                · have h' : (v != -1) = true := by simpa using h
                  rw [h'] at this; simp [bit] at this
              have c2 := guard_checked g7 e2 (p := !decide (x = t.lo)) (by
                    intro c hc; simp only [decide_eq_true_eq] at hc; subst hc
                    rw [nev.2]; exact least_is hs (g2.facts (Nat.le_of_eq n1.symm) h.facts) ha1 hx)
              refine (c2.2.2 (by
                rw [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hf
                rcases hf.2 with g | g
                · rw [hm] at g; exact absurd g (by decide)
                · rw [g]; rfl)).bind ?_
              rintro t4 ⟨ρ2, g8, g9⟩
              refine (m2 g9 .nil).2.mono ?_
              rintro t5 ⟨ρ3, g10, g11, _⟩
              exact ⟨ρ3, (g2.trans (g8.le (by omega)) (Nat.le_refl _)).trans (g10.le (by omega)) (Nat.le_refl _), g11⟩
      · exact absurd e (by simp)
    · exact absurd e (by simp)

/-! ### Memory of the program -/

theorem not_owned {p : W} {w : Nat} (h : ¬ B.k.owns p w) {i : Nat} (hi : i < w) :
    ¬ (B.k.lim ≤ (p + BitVec.ofNat 64 i).toNat + guard ∧ (p + BitVec.ofNat 64 i).toNat < B.k.top) := fun g => h ⟨i, hi, g⟩

theorem no_fault {p : W} {w : Nat} (h : ¬ B.k.owns p w) (hw : 0 < w) : B.k.faults p = false := by
  have h0 := not_owned h hw
  rw [show p + BitVec.ofNat 64 0 = p by simp] at h0
  have := B.room
  simp only [Stack.faults, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem Rep.read (h : Rep B ρ σ s m) {p : W} {w : Nat} (ho : ¬ B.k.owns p w) : ld s.mem p w = ld m p w :=
  ld_congr fun i hi => h.out _ (by have := not_owned ho hi; omega)

theorem Rep.write (h : Rep B ρ σ s m) {p x : W} {w : Nat} (ho : ¬ B.k.owns p w) :
    Rep B ρ σ { s with mem := st s.mem p w x } (st m p w x) := by
  have ne : ∀ y : W, B.k.lim ≤ y.toNat → y.toNat < B.k.top → st s.mem p w x y = s.mem y := by
    intro y h1 h2
    refine st_out fun i hi e => ?_
    have := not_owned ho hi
    rw [← e] at this; omega
  have ht := B.top
  exact { h with
    frame := by
      intro o t ho'
      have ⟨g1, g2⟩ := h.frame o t ho'
      refine ⟨g1, ?_⟩
      have e := at_nat B (o := o) (by have := g1.1; omega) (by have := g1.2; omega)
      have : ld (st s.mem p w x) (B.at o) 8 = ld s.mem (B.at o) 8 := by
        refine ld_congr fun i hi => ne _ ?_ ?_
        · rw [addr_nat (by have := g1.2; omega)]; have := g1.1; omega
        · rw [addr_nat (by have := g1.2; omega)]; have := g1.2; omega
      show Is ρ σ.n t (ld (st s.mem p w x) (B.at o) 8)
      rw [this]; exact g2
    out := by
      intro y hy
      show st s.mem p w x y = st m p w x y
      rw [st_at, st_at]; split
      · rfl
      · exact h.out y hy
    above := by
      intro y h1 h2
      exact (ne y (by have := B.room; omega) h2).trans (h.above y h1 h2) }

/-- Another memory: the stack as it was, the rest that of the program. -/
theorem Rep.mems (h : Rep B ρ σ s m) {M M' : Mem} (h1 : ∀ x : W, B.k.lim ≤ x.toNat → x.toNat < B.k.top → M x = s.mem x)
    (h2 : ∀ x : W, ¬ (B.k.lim ≤ x.toNat ∧ x.toNat < B.k.top) → M x = M' x) (h3 : M.io = M'.io) : Rep B ρ σ { s with mem := M } M' := by
  have ht := B.top
  exact { h with
    frame := by
      intro o t ho
      have ⟨g1, g2⟩ := h.frame o t ho
      refine ⟨g1, ?_⟩
      have e := at_nat B (o := o) (by have := g1.1; omega) (by have := g1.2; omega)
      have : ld M (B.at o) 8 = ld s.mem (B.at o) 8 := by
        refine ld_congr fun i hi => h1 _ ?_ ?_
        · rw [addr_nat (by have := g1.2; omega)]; have := g1.1; omega
        · rw [addr_nat (by have := g1.2; omega)]; have := g1.2; omega
      show Is ρ σ.n t (ld M (B.at o) 8)
      rw [this]; exact g2
    out := h2
    io := h3
    above := fun y g1 g2 => (h1 y (by have := B.room; omega) g2).trans (h.above y g1 g2) }

theorem Rep.more (h : Rep B ρ σ s m) {ρ' : Names} (ag : Agree σ.n ρ ρ') {n' : Nat} (hn : σ.n ≤ n') : Rep B ρ' { σ with n := n' } s m :=
  { h with
    sp := by rw [← ag 0 h.n0]; exact h.sp
    n0 := Nat.lt_of_lt_of_le h.n0 hn
    regs := fun r t e => ag.is hn (h.regs r t e)
    fl := fun k x y e => by have ⟨a, b, h1, h2, h3⟩ := h.fl k x y e; exact ⟨a, b, ag.is hn h1, ag.is hn h2, h3⟩
    frame := fun o t e => ⟨(h.frame o t e).1, ag.is hn (h.frame o t e).2⟩
    facts := ag.facts hn h.facts
    byte := fun r t e => by have ⟨w, h1, h2⟩ := h.byte r t e; exact ⟨w, ag.is hn h1, h2⟩ }

/-- A new name for a word, put into a register. -/
theorem Rep.name (h : Rep B ρ σ s m) (hb : σ.byte = none) (d : Reg) {t : IntTy} (ht : t.good) {w : W} (hw : t.canon w = w) :
    Agree σ.n ρ (named ρ σ.n [w]) ∧ Is (named ρ σ.n [w]) (σ.n + 1) (.sym σ.n t) w ∧
    Rep B (named ρ σ.n [w]) { σ.set d (some (.sym σ.n t)) with n := σ.n + 1 } { s with r := put s.r d w } m := by
  have ag := named_agree ρ σ.n [w]
  have e : named ρ σ.n [w] σ.n = w := by simp [named]
  have i : Is (named ρ σ.n [w]) (σ.n + 1) (.sym σ.n t) w := ⟨⟨by omega, ht, by rw [e]; exact hw⟩, e⟩
  refine ⟨ag, i, ?_⟩
  exact (h.more ag (Nat.le_succ _)).set hb d (some (.sym σ.n t)) w (fun u e => by cases e; exact i)

theorem Rep.known (h : Rep B ρ σ s m) {a : Tm} {w : W} (ha : a.eval ρ = w) : Rep B ρ (σ.known a w) s m :=
  { h with
    regs := by
      intro r t e
      simp only [Sym.known, Sym.reg, List.getElem?_map, List.getElem?_zipIdx] at e
      cases hr : σ.regs[r.val]? with
      | none => simp [hr] at e
      | some x =>
        simp only [hr, Option.map_some, Option.join_some] at e
        split at e
        · rename_i hx; cases e; have hx := hx.1; subst hx
          have := h.regs r a (by simp [Sym.reg, hr])
          exact ⟨trivial, ha.symm.trans this.2⟩
        · exact h.regs r t (by simp [Sym.reg, hr, e]) }

theorem Rep.fact (h : Rep B ρ σ s m) {G : List Fact} (hG : FactsOk ρ σ.n G) : Rep B ρ { σ with facts := G } s m := { h with facts := hG }

theorem canon_byte {v : W} (h : v.toNat < 2) : truth.canon v = v := by
  rw [canon_u_iff (by simp [IntTy.good, truth]) rfl]; simpa [IntTy.bits, truth] using h

theorem ld1_lt (m : Mem) (p : W) : (ld m p 1).toNat < 256 := by
  rw [ld_low m p 1 (by omega), BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- What is read as a number of type t. -/
theorem read_ty {t : IntTy} (ht : t.good) {w : Nat} {sx : Bool} (hw : w = t.bytes) (h1 : t.bits = 8 * w ∨ t = truth) (h2 : sx = t.signed ∨ w = 8) (m : Mem) (p : W)
    (h3 : ¬ (t.top = 0 ∧ 2 ≤ (ld m p 1).toNat)) : widen w sx (ld m p w) = t.canon (ld m p t.bytes) := by
  subst hw
  rcases h1 with h1 | h1
  · obtain ⟨top, s⟩ := t
    simp only [IntTy.bits, IntTy.bytes] at h1 h2 ⊢
    rcases ht with g | g | g | g | g <;> simp only at g <;> subst g
    · rw [widen8, canon64]
    · have : sx = s := by simpa using h2
      subst this; exact widen_canon (by simp) _ _
    · have : sx = s := by simpa using h2
      subst this; exact widen_canon (by simp) _ _
    · have : sx = s := by simpa using h2
      subst this; exact widen_canon (by simp) _ _
    · simp at h1
  · subst h1
    have : sx = false := by simpa [truth, IntTy.bytes] using h2
    subst this
    have h4 : (ld m p 1).toNat < 2 := by simp [truth] at h3; omega
    show widen 1 false (ld m p 1) = truth.canon (ld m p 1)
    rw [canon_byte h4, widen_canon (by simp)]
    have g : (IntTy.mk (8 * 1 - 1) false).good := by simp [IntTy.good]
    rw [canon_u_iff g rfl]; simp only [IntTy.bits]; omega

theorem bytes_pos (t : IntTy) : 0 < t.bytes := by unfold IntTy.bytes; omega
theorem bytes_le {t : IntTy} (h : t.good) : t.bytes ≤ 8 := by have := good_top h; unfold IntTy.bytes; omega

end Ki.Code
