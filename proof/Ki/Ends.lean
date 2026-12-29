import Ki.Sound
/-!
That a program comes to an end. `endsFun` looks at a function that has a measure: every loop in it has one too, the measure of a loop is less in each
round, and what it calls has a measure that is less than its own. `Ki.checked_ends`: then the function, called where its `:pre` holds, comes
to an end, whatever it is given: with a value or stopped.
-/
namespace Ki

/-- In the order of a dictionary, new is before old, and where they differ first old is not below 0. -/
def lessCond : List Term → List Term → Cond
  | a :: as, b :: bs => .or (.and (.le (.lit 0) b) (.le (.add a (.lit 1)) b)) (.and (Cond.eq a b) (lessCond as bs))
  | _, _ => .ff

/-- Does it follow from F? The numbers written out in front (the functions called are below those that call them) are looked at first. -/
def lessOk (F : List Cond) : List Term → List Term → Bool
  | .lit a :: as, .lit b :: bs => decide (0 ≤ b ∧ a < b) || (decide (a = b) && lessOk F as bs)
  | as, bs => [bs.length, 1, 2, 3].any fun k => entails F (lessCond (as.take k) (bs.take k))

/-- A measure of the first n places, that says nothing of memory. -/
def plain (n : Nat) (ms : List Term) : Bool := ms.all fun m => m.fits n && m.clean .every

/-- The same walk as `check`. me: the measure of the function; `(b, m, ms)`: that of the loop around, whose m variables are from place b on. -/
def ends (P : Prog) (me : List Term) (n : Nat) (F : List Cond) (loop : Option (Nat × Nat × List Term)) : Exp → Bool
  | .ite c a b => ends P me n (c :: F) loop a && ends P me n (.not c :: F) loop b
  | .bind x says body =>
    ends P me n F none x && ends P me (n + 1) (says :: fact P n x :: (besides n F x ++ keep n (writes P x) F)) loop body
  | .loop inits inv dec body => match dec with
    | none => false
    | some ms => plain (n + inits.length) ms &&
      ends P me (n + inits.length) (inv :: keep n (writes P body) F) (some (n, inits.length, ms)) body
  | .recur args => match loop with
    | none => false
    | some (b, _, ms) => lessOk F (ms.map (·.inst b args)) ms
  | .call _ f args => match P[f]? with
    | none => false
    | some d => match d.dec with
      | none => false
      | some ds => lessOk F (ds.map (·.inst 0 args)) me
  | _ => true

/-- d has no measure (then nothing is said of it), or it ends. -/
def endsFun (P : Prog) (d : Fun) : Bool := match d.dec with
  | none => true
  | some ms => plain d.arity ms && ends P ms d.arity [d.pre] none d.body

def endsProg (P : Prog) : Bool := (P.map fun d => Task.spawn fun _ => endsFun P d).all (·.get)

/-! ### More steps change nothing -/

theorem more_steps (W : World) (P : Prog) (f : Nat) :
    (∀ e env h, eval W P f env h e ≠ .fuel → eval W P (f + 1) env h e = eval W P f env h e) ∧
      (∀ body env h vs, evalLoop W P f env h vs body ≠ .fuel → evalLoop W P (f + 1) env h vs body = evalLoop W P f env h vs body) := by
  induction f with
  | zero => exact ⟨fun _ _ _ h => absurd (by simp only [eval]) h, fun _ _ _ _ h => absurd (by simp only [evalLoop]) h⟩
  | succ f ih =>
    obtain ⟨ie, il⟩ := ih
    constructor
    · intro e env h hn
      cases e with
      | ite c a b =>
        rw [eval] at hn ⊢; rw [eval]
        split at hn
        · rename_i hc; simp only [hc, ite_true]; exact ie _ _ _ hn
        · rename_i hc; simp only [hc]; exact ie _ _ _ hn
      | bind x says body =>
        rw [eval] at hn ⊢; rw [eval]
        have hx : eval W P f env h x ≠ .fuel := by intro hx; rw [hx] at hn; exact hn rfl
        rw [ie _ _ _ hx]
        cases hr : eval W P f env h x with
        | val v g => rw [hr] at hn; exact ie _ _ _ hn
        | _ => rfl
      | loop inits inv dec body =>
        rw [eval] at hn ⊢; rw [eval]
        exact il _ _ _ _ hn
      | call chk g args =>
        rw [eval] at hn ⊢; rw [eval]
        cases hg : P[g]? with
        | none => rfl
        | some d =>
          rw [hg] at hn
          dsimp only at hn ⊢
          split
          · rename_i h1; rw [ite_eq_left h1] at hn
            split
            · rename_i h2; rw [ite_eq_left h2] at hn
              have hx : eval W P f (args.map (Atom.eval (env, h))) h d.body ≠ .fuel := by intro hx; rw [hx] at hn; exact hn rfl
              rw [ie _ _ _ hx]
            · rfl
          · rfl
      | _ => rw [eval, eval]
    · intro body env h vs hn
      rw [evalLoop] at hn ⊢; rw [evalLoop]
      have hx : eval W P f (env ++ vs) h body ≠ .fuel := by intro hx; rw [hx] at hn; exact hn rfl
      rw [ie _ _ _ hx]
      cases hr : eval W P f (env ++ vs) h body with
      | recur ws g =>
        rw [hr] at hn
        dsimp only at hn ⊢
        split
        · rename_i h1; rw [ite_eq_left h1] at hn; exact il _ _ _ _ hn
        · rfl
      | _ => rfl

theorem steps_le (W : World) (P : Prog) {f g : Nat} (hfg : f ≤ g) (e : Exp) (env : Env) (h : Heap) (hn : eval W P f env h e ≠ .fuel) :
    eval W P g env h e = eval W P f env h e := by
  induction hfg with
  | refl => rfl
  | step _ ih => rw [(more_steps W P _).1 e env h (by rw [ih]; exact hn), ih]

theorem steps_loop_le (W : World) (P : Prog) {f g : Nat} (hfg : f ≤ g) (body : Exp) (env : Env) (h : Heap) (vs : List Val)
    (hn : evalLoop W P f env h vs body ≠ .fuel) : evalLoop W P g env h vs body = evalLoop W P f env h vs body := by
  induction hfg with
  | refl => rfl
  | step _ ih => rw [(more_steps W P _).2 body env h vs (by rw [ih]; exact hn), ih]

/-! ### The order -/

/-- new is before old: where they differ first, new is less and old is not below 0. -/
def Before : List Int → List Int → Prop
  | a :: as, b :: bs => (0 ≤ b ∧ a < b) ∨ (a = b ∧ Before as bs)
  | _, _ => False

theorem acc_before (k : Nat) : ∀ l : List Int, l.length ≤ k → Acc (fun x y => x.length ≤ k ∧ Before x y) l := by
  induction k with
  | zero =>
    intro l hl
    cases l with
    | nil => exact ⟨_, fun y hy => by cases y <;> exact hy.2.elim⟩
    | cons a as => simp at hl
  | succ k ih =>
    -- by how large the first number is, then by the rest
    have key : ∀ n : Nat, ∀ b : Int, (b + 1).toNat ≤ n → ∀ bs : List Int, bs.length ≤ k →
        Acc (fun x y => x.length ≤ k + 1 ∧ Before x y) (b :: bs) := by
      intro n
      induction n with
      | zero =>
        intro b hb bs hbs
        induction ih bs hbs with
        | intro bs _ jh =>
          refine ⟨_, fun y hy => ?_⟩
          cases y with
          | nil => exact hy.2.elim
          | cons a as =>
            have hl : as.length ≤ k := by have := hy.1; simp at this; omega
            rcases hy.2 with h | ⟨h1, h2⟩
            · omega
            · subst h1; exact jh as ⟨hl, h2⟩ hl
      | succ n jn =>
        intro b hb bs hbs
        induction ih bs hbs with
        | intro bs _ jh =>
          refine ⟨_, fun y hy => ?_⟩
          cases y with
          | nil => exact hy.2.elim
          | cons a as =>
            have hl : as.length ≤ k := by have := hy.1; simp at this; omega
            rcases hy.2 with h | ⟨h1, h2⟩
            · exact jn a (by omega) as hl
            · subst h1; exact jh as ⟨hl, h2⟩ hl
    intro l hl
    cases l with
    | nil => exact ⟨_, fun y hy => by cases y <;> exact hy.2.elim⟩
    | cons a as => exact key _ a (Nat.le_refl _) as (by simp at hl; omega)

theorem before_take (k : Nat) : ∀ as bs : List Int, Before (as.take k) (bs.take k) → Before as bs := by
  induction k with
  | zero => intro as bs h; simp only [List.take_zero] at h; exact h.elim
  | succ k ih =>
    intro as bs h
    cases as with
    | nil => simp only [List.take_nil] at h; exact h.elim
    | cons a as =>
      cases bs with
      | nil => simp only [List.take_nil, List.take_succ_cons] at h; exact h.elim
      | cons b bs =>
        simp only [List.take_succ_cons] at h
        rcases h with h | ⟨h1, h2⟩
        · exact .inl h
        · exact .inr ⟨h1, ih as bs h2⟩

theorem lessCond_sound (s : Sta) : ∀ as bs : List Term, (lessCond as bs).eval s = true → Before (as.map (·.eval s)) (bs.map (·.eval s)) := by
  intro as
  induction as with
  | nil => intro bs h; simp [lessCond, Cond.eval] at h
  | cons a as ih =>
    intro bs h
    cases bs with
    | nil => simp [lessCond, Cond.eval] at h
    | cons b bs =>
      simp only [lessCond, or_eval, and_eval, le_eval, Cond.eq_eval, Term.eval] at h
      rcases h with h | ⟨h1, h2⟩
      · exact .inl ⟨h.1, by show a.eval s < b.eval s; omega⟩
      · exact .inr ⟨h1, ih bs h2⟩

theorem lessOk_sound (s : Sta) (F : List Cond) (hF : All s F) : ∀ as bs : List Term, lessOk F as bs = true →
    Before (as.map (·.eval s)) (bs.map (·.eval s)) := by
  intro as bs h
  fun_induction lessOk F as bs with
  | case1 a as b bs ih =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨h1, ih h2⟩
  | case2 as bs =>
    simp only [List.any_eq_true] at h
    obtain ⟨k, _, h⟩ := h
    have := lessCond_sound s _ _ (entails_sound s _ _ h hF)
    rw [List.map_take, List.map_take] at this
    exact before_take k _ _ this

/-! ### The end -/

theorem same_every (h g : Heap) : Same .every h g := by
  intro k l i hk; simp [Touch.every, Touch.hits, Touch.has] at hk

/-- What a plain measure comes to depends on the first places alone. -/
theorem plain_eval {n : Nat} {ms : List Term} (hp : plain n ms = true) (env ws : Env) (h g : Heap) (hn : env.length = n) :
    ms.map (·.eval (env ++ ws, g)) = ms.map (·.eval (env, h)) := by
  simp only [plain, List.all_eq_true, Bool.and_eq_true] at hp
  refine List.map_congr_left fun m hm => ?_
  rw [Term.fits_eval env ws g m (by rw [hn]; exact (hp m hm).1), Term.clean_eval env (same_every h g) m (hp m hm).2]

/-- A run that comes to an end; if with `recur`, then the measure of the loop is less for the new values than `lo`, what it was. -/
def Stops (W : World) (P : Prog) (env : Env) (h : Heap) (loop : Option (Nat × Nat × List Term)) (lo : List Int) (e : Exp) : Prop :=
  ∃ f, eval W P f env h e ≠ .fuel ∧ ∀ ws g, eval W P f env h e = .recur ws g → ∀ b m ms, loop = some (b, m, ms) →
    Before (ms.map (·.eval (env.take b ++ ws, g))) lo

theorem inst_map (env : Env) (h : Heap) (b : Nat) (args : List Atom) (hb : b ≤ env.length) (ms : List Term) :
    (ms.map (·.inst b args)).map (·.eval (env, h)) = ms.map (·.eval (env.take b ++ args.map (Atom.eval (env, h)), h)) := by
  rw [List.map_map]
  exact List.map_congr_left fun m _ => by simp only [Function.comp, Term.inst_eval env h b args hb, under]

/-- An expression that `check` and `ends` say yes to comes to an end, if the functions of a measure below `vals`, that of the function it is in, do. -/
theorem stops (W : World) (P : Prog) (hP : checkProg P = true) (me : List Term) (vals : List Int)
    (calls : ∀ d ∈ P, ∀ ds, d.dec = some ds → ∀ (vs : List Val) (h : Heap), vs.length = d.arity → d.pre.eval (vs, h) = true →
      Before (ds.map (·.eval (vs, h))) vals → ∃ f, eval W P f vs h d.body ≠ .fuel) :
    ∀ (e : Exp) (env : Env) (h : Heap) (F : List Cond) (post : Post) (cl : Loop) (loop : Option (Nat × Nat × List Term)) (lo : List Int),
      All (env, h) F → (∀ (ws : Env) (g : Heap), me.map (·.eval (env ++ ws, g)) = vals) →
      (∀ k q, post = some (k, q) → k ≤ env.length) → (∀ b m inv, cl = some (b, m, inv) → b ≤ env.length) →
      (∀ b m ms, loop = some (b, m, ms) → b ≤ env.length ∧ ∀ (ws : Env) (g : Heap), ms.map (·.eval (env ++ ws, g)) = lo) →
      check P env.length F post cl e = true → ends P me env.length F loop e = true → Stops W P env h loop lo e := by
  -- what comes to an end at once
  have now : ∀ (e : Exp) (env : Env) (h : Heap) (loop : Option (Nat × Nat × List Term)) (lo : List Int),
      (∀ ws g, eval W P 1 env h e ≠ .recur ws g) → eval W P 1 env h e ≠ .fuel → Stops W P env h loop lo e :=
    fun e env h loop lo h1 h2 => ⟨1, h2, fun ws g hw => absurd hw (h1 ws g)⟩
  intro e
  induction e with
  | ite c x y ihx ihy =>
    intro env h F post cl loop lo hF hv hp hl hb hc he
    simp only [check, Bool.and_eq_true] at hc
    simp only [ends, Bool.and_eq_true] at he
    cases hx : c.eval (env, h) with
    | true =>
      obtain ⟨f, h1, h2⟩ := ihx env h (c :: F) post cl loop lo (All.cons hx hF) hv hp hl hb hc.1 he.1
      exact ⟨f + 1, by simpa [eval, hx] using h1, by simpa [eval, hx] using h2⟩
    | false =>
      obtain ⟨f, h1, h2⟩ := ihy env h (.not c :: F) post cl loop lo (All.cons (by simp [Cond.eval, hx]) hF) hv hp hl hb hc.2 he.2
      exact ⟨f + 1, by simpa [eval, hx] using h1, by simpa [eval, hx] using h2⟩
  | bind x says body ihx ihb =>
    intro env h F post cl loop lo hF hv hp hl hb hc he
    simp only [check, Bool.and_eq_true] at hc
    simp only [ends, Bool.and_eq_true] at he
    have hsays : ∀ k q, some (env.length, says) = some (k, q) → k ≤ env.length := by
      intro k q hk; injection hk with hk; injection hk with hk; omega
    obtain ⟨f, h1, _⟩ := ihx env h F (some (env.length, says)) none none [] hF hv hsays (by simp) (by simp) hc.1 he.1
    have hx := (runs W P hP f).1 x env h F (some (env.length, says)) none hF hsays (by simp) hc.1
    cases hr : eval W P f env h x with
    | fuel => exact absurd hr h1
    | val v g =>
      have hsame := (frames W P hP f).1 x env h
      rw [hr] at hsame
      have hs : says.eval (env ++ [v], g) = true := by
        have := hx.1; rw [hr] at this
        have := this env.length says rfl
        rwa [List.take_length] at this
      obtain ⟨k, k1, k2⟩ := ihb (env ++ [v]) g (says :: fact P env.length x :: (besides env.length F x ++ keep env.length (writes P x) F)) post cl loop lo
        (All.cons hs (All.cons (hx.2 v g hr) ((besides_sound W P f env h g F x v hF hr).append (hF.keep hsame [v]))))
        (fun ws k => by rw [List.append_assoc]; exact hv _ _)
        (fun k q hk => by have := hp k q hk; simp; omega) (fun b m inv hk => by have := hl b m inv hk; simp; omega)
        (fun b m ms hk => by have := hb b m ms hk; exact ⟨by simp; omega, fun ws k => by rw [List.append_assoc]; exact this.2 _ _⟩)
        (by simpa using hc.2) (by simpa using he.2)
      have e1 : eval W P (max f k + 1) env h (.bind x says body) = eval W P k (env ++ [v]) g body := by
        simp only [eval]
        rw [steps_le W P (Nat.le_max_left f k) x env h h1, hr]
        exact steps_le W P (Nat.le_max_right f k) body _ _ k1
      refine ⟨max f k + 1, by rw [e1]; exact k1, ?_⟩
      intro ws j hw b m ms hlp
      rw [e1] at hw
      have := k2 ws j hw b m ms hlp
      rwa [List.take_append_of_le_length (hb b m ms hlp).1] at this
    | recur ws g => exact ⟨f + 1, by simp [eval, hr], by simp [eval, hr]⟩
    | stop => exact ⟨f + 1, by simp [eval, hr], by simp [eval, hr]⟩
    | wrong => exact ⟨f + 1, by simp [eval, hr], by simp [eval, hr]⟩
    | stuck => exact ⟨f + 1, by simp [eval, hr], by simp [eval, hr]⟩
  | loop inits inv dec body ih =>
    intro env h F post cl loop lo hF hv hp hl hb hc he
    simp only [check, Bool.and_eq_true] at hc
    cases dec with
    | none => simp [ends] at he
    | some ms =>
    simp only [ends, Bool.and_eq_true] at he
    have h0 := entails_sound (env, h) _ _ hc.1 hF
    rw [Cond.inst_eval _ _ _ _ (Nat.le_refl _), under, List.take_length] at h0
    -- the rounds, from any values of the variables
    have rounds : ∀ l : List Int, Acc (fun x y => x.length ≤ ms.length ∧ Before x y) l → ∀ (vs : List Val) (g : Heap), vs.length = inits.length →
        ms.map (·.eval (env ++ vs, g)) = l → inv.eval (env ++ vs, g) = true → All (env, g) (keep env.length (writes P body) F) →
        ∃ f, evalLoop W P f env g vs body ≠ .fuel := by
      intro l hacc
      induction hacc with
      | intro l _ jh =>
        intro vs g hn hm hi hK
        have hlen : (env ++ vs).length = env.length + inits.length := by simp [hn]
        have hG : All (env ++ vs, g) (inv :: keep env.length (writes P body) F) := All.cons hi (hK.again (Same.refl _ g) vs)
        have hpp : ∀ k q, post = some (k, q) → k ≤ (env ++ vs).length := fun k q hk => by have := hp k q hk; simp; omega
        have hll : ∀ b m i, some (env.length, inits.length, inv) = some (b, m, i) → b ≤ (env ++ vs).length := fun b m i hk => by
          injection hk with hk; injection hk with hk; simp; omega
        have hcc : check P (env ++ vs).length (inv :: keep env.length (writes P body) F) post (some (env.length, inits.length, inv)) body = true := by
          rw [hlen]; exact hc.2
        obtain ⟨f, h1, h2⟩ := ih (env ++ vs) g (inv :: keep env.length (writes P body) F) post (some (env.length, inits.length, inv))
          (some (env.length, inits.length, ms)) l hG (fun ws k => by rw [List.append_assoc]; exact hv _ _) hpp hll
          (fun b m ns hk => by
            injection hk with hk; injection hk with hk hk2; injection hk2 with _ hk2; subst hk; subst hk2
            exact ⟨by simp, fun ws k => by rw [plain_eval he.1 (env ++ vs) ws g k hlen]; exact hm⟩)
          hcc (by rw [hlen]; exact he.2)
        have hb' := ((runs W P hP f).1 body (env ++ vs) g _ post _ hG hpp hll hcc).1
        have hsame := (frames W P hP f).1 body (env ++ vs) g
        cases hr : eval W P f (env ++ vs) g body with
        | fuel => exact absurd hr h1
        | recur ws k =>
          rw [hr] at hb' hsame
          obtain ⟨b, m, i, e1, e2, e3⟩ := hb'
          injection e1 with e1; injection e1 with hb1 e1; injection e1 with hm1 hi1
          subst hb1; subst hm1; subst hi1
          have hlt := h2 ws k hr _ _ _ rfl
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at e3 hlt
          obtain ⟨j, hj⟩ := jh _ ⟨by simp, hlt⟩ ws k e2 rfl e3 (by have := hK.again hsame []; rwa [List.append_nil] at this)
          refine ⟨max f j + 1, ?_⟩
          simp only [evalLoop]
          rw [steps_le W P (Nat.le_max_left f j) body _ _ h1, hr]
          simp only [e2, hn, ite_true]
          rw [steps_loop_le W P (Nat.le_max_right f j) body _ _ _ hj]; exact hj
        | val v k => exact ⟨f + 1, by simp [evalLoop, hr]⟩
        | stop => exact ⟨f + 1, by simp [evalLoop, hr]⟩
        | wrong => exact ⟨f + 1, by simp [evalLoop, hr]⟩
        | stuck => exact ⟨f + 1, by simp [evalLoop, hr]⟩
    have hK : All (env, h) (keep env.length (writes P body) F) := by have := hF.keep (Same.refl (writes P body) h) []; rwa [List.append_nil] at this
    obtain ⟨f, hf⟩ := rounds _ (acc_before ms.length _ (by simp)) (inits.map (Atom.eval (env, h))) h (by simp) rfl h0 hK
    refine ⟨f + 1, by simpa only [eval] using hf, ?_⟩
    intro ws g hw
    simp only [eval] at hw
    have := (runs W P hP f).2 body env h (inits.map (Atom.eval (env, h))) F post inv hK hp h0 (by simpa using hc.2)
    rw [hw] at this
    obtain ⟨b, m, i, e1, _⟩ := this
    cases e1
  | recur args =>
    intro env h F post cl loop lo hF hv hp hl hb hc he
    refine ⟨1, by simp [eval], ?_⟩
    intro ws g hw b m ms hlp
    subst hlp
    simp only [eval] at hw
    injection hw with hw hg
    subst hw; subst hg
    simp only [ends] at he
    have := lessOk_sound (env, h) F hF _ _ he
    rw [inst_map env h b args (hb b m ms rfl).1] at this
    have hlo := (hb b m ms rfl).2 [] h
    rw [List.append_nil] at hlo
    rwa [hlo] at this
  | call chk g args =>
    intro env h F post cl loop lo hF hv hp hl hb hc he
    simp only [ends] at he
    cases hg : P[g]? with
    | none => simp [hg] at he
    | some d =>
      cases hd : d.dec with
      | none => simp [hg, hd] at he
      | some ds =>
        simp only [hg, hd] at he
        by_cases hn : args.length = d.arity
        · cases hpre : d.pre.eval (args.map (Atom.eval (env, h)), h) with
          | false => refine ⟨1, ?_, ?_⟩ <;> cases hk : chk.isKept <;> simp [eval, hg, hn, hpre, failed, hk]
          | true =>
            have hb4 := lessOk_sound (env, h) F hF _ _ he
            rw [inst_map env h 0 args (Nat.zero_le _)] at hb4
            have hv0 := hv [] h
            rw [List.append_nil] at hv0
            rw [hv0, List.take_zero, List.nil_append] at hb4
            obtain ⟨f, hf⟩ := calls d (List.mem_of_getElem? hg) ds hd _ h (by simpa using hn) hpre hb4
            refine ⟨f + 1, ?_, ?_⟩
            · simp only [eval, hg, hn, hpre, ite_true]
              cases hr : eval W P f (args.map (Atom.eval (env, h))) h d.body <;> simp_all
            · simp only [eval, hg, hn, hpre, ite_true]
              cases hr : eval W P f (args.map (Atom.eval (env, h))) h d.body <;> simp
        · refine ⟨1, ?_, ?_⟩ <;> simp [eval, hg, hn]
  | arith op t chk a b =>
    intros; apply now <;> (simp only [eval]; repeat' split) <;> simp [failed] <;> split <;> simp
  | cast t chk a =>
    intros; apply now <;> (simp only [eval]; repeat' split) <;> simp [failed] <;> split <;> simp
  | get t k chk a i =>
    intros; apply now <;> (simp only [eval]; repeat' split) <;> simp [failed] <;> split <;> simp
  | set t k chk a i v =>
    intros; apply now <;> (simp only [eval]; repeat' split) <;> simp [failed] <;> split <;> simp
  | _ => intros; apply now <;> (simp only [eval]; repeat' split) <;> simp

/-- The checker said yes to the program P, and that its functions end. Then a function of P that has a measure, called with any values and any
memory for which its `:pre` holds, is done after some number of steps: it returned, or it was stopped. -/
theorem checked_ends (W : World) (P : Prog) (hP : checkProg P = true) (hE : endsProg P = true) (d : Fun) (hd : d ∈ P) (hm : d.dec.isSome = true)
    (vs : List Val) (h : Heap) (hn : vs.length = d.arity) (hpre : d.pre.eval (vs, h) = true) :
    ∃ steps, ∀ more, steps ≤ more → eval W P more vs h d.body ≠ .fuel := by
  -- no measure has more parts than the longest
  obtain ⟨K, hK⟩ : ∃ K, ∀ e ∈ P, ∀ ds, e.dec = some ds → ds.length ≤ K := by
    clear hP hE hd
    induction P with
    | nil => exact ⟨0, by simp⟩
    | cons p P ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨max K ((p.dec.getD []).length), fun e he ds hds => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · simp only [hds, Option.getD_some]; omega
      · have := hK e he ds hds; omega
  have all : ∀ l : List Int, Acc (fun x y => x.length ≤ K ∧ Before x y) l → ∀ d ∈ P, ∀ ds, d.dec = some ds → ∀ (vs : List Val) (h : Heap),
      vs.length = d.arity → d.pre.eval (vs, h) = true → ds.map (·.eval (vs, h)) = l → ∃ f, eval W P f vs h d.body ≠ .fuel := by
    intro l hacc
    induction hacc with
    | intro l _ jh =>
      intro d hd ds hds vs h hn hpre hl
      have hc := checked_fun hP hd
      simp only [checkFun, Bool.and_eq_true] at hc
      have he : endsFun P d = true := by
        simp only [endsProg, List.all_map, List.all_eq_true] at hE; exact hE d hd
      simp only [endsFun, hds, Bool.and_eq_true] at he
      obtain ⟨f, h1, _⟩ := stops W P hP ds l
        (fun e he es hes ws g h1 h2 h3 => jh _ ⟨by simpa using hK e he es hes, h3⟩ e he es hes ws g h1 h2 rfl)
        d.body vs h [d.pre] (some (d.arity, d.post)) none none [] (All.cons hpre (by intro c hc; cases hc))
        (fun ws g => by rw [plain_eval he.1 vs ws h g hn]; exact hl)
        (by intro k q hk; injection hk with hk; injection hk with hk; omega) (by simp) (by simp)
        (by rw [hn]; exact hc.2) (by rw [hn]; exact he.2)
      exact ⟨f, h1⟩
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨f, hf⟩ := all _ (acc_before K _ (by simpa using hK d hd ds hds)) d hd ds hds vs h hn hpre rfl
  exact ⟨f, fun more hle => by rw [steps_le W P hle _ _ _ hf]; exact hf⟩

end Ki
