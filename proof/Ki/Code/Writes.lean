import Ki.Code.Digits
/-!
Writing until all is written. The kernel may take fewer bytes than it is given, or none for want of room (it answers -11, if the output is not to be waited for); then what is left is given again, after a wait
in `poll`. Here is what the three machines have in common; `Print.lean` has their instructions.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-- How a machine calls the kernel: the registers of the number of the call and of the first three words, those of the answer and of the stack, the number of `write`; those in which the piece keeps the address and
the length while it waits; how far the stack goes down for that; what a call takes from the program (`lost`), and all that the piece may change. `calls`: where the calls stand, `long`: the bytes of one. -/
structure Os where
  nr : Nat
  fd : Nat
  adr : Nat
  len : Nat
  ans : Nat
  sp : Nat
  no : W
  poll : W
  k1 : Nat
  k2 : Nat
  down : W
  lost : List Nat
  all : List Nat
  calls : List Nat
  long : Nat

def Os.asks (o : Os) (u : State) (text : List (BitVec 8)) : Prop := Asks u o.nr o.fd o.adr o.len o.no text
/-- The kernel is asked to wait until the standard output takes something: `poll` of one file, number 1, for writing (4). -/
structure Os.waits (o : Os) (u : State) : Prop where
  call : u.r o.nr = o.poll
  one : u.r o.adr = 1
  what : u.r o.fd = u.r o.sp ∧ wd u.mem (u.r o.sp) = 0x400000001

/-- The program goes on after a call made at u: the kernel gives an answer; it may change `lost`. -/
def Os.back (o : Os) (u v : State) : Prop := v.pc = u.pc + o.long ∧ ∀ q, q ∉ o.lost → v.r q = u.r q

/-- From s on, if the kernel gives these answers (0: no room; n: it took n bytes), what it took is `out`, in this order, and then P holds. Whatever else the kernel leaves in the registers. -/
inductive Says (c : Code) (o : Os) (P : State → Prop) : State → List Nat → List (BitVec 8) → Prop
  | done {s u : State} : Go c s u → P u → Says c o P s [] []
  | took {s u : State} {text out : List (BitVec 8)} {n : Nat} {ks : List Nat} : Go c s u → u.pc ∈ o.calls → o.asks u text → 1 ≤ n → n ≤ text.length →
      (∀ v, o.back u v → v.mem = u.mem → v.r o.ans = BitVec.ofNat 64 n → Says c o P v ks out) → Says c o P s (n :: ks) (text.take n ++ out)
  | full {s u : State} {text out : List (BitVec 8)} {ks : List Nat} : Go c s u → u.pc ∈ o.calls → o.asks u text →
      (∀ v, o.back u v → v.mem = u.mem → v.r o.ans = 0 - 11 → Says c o P v ks out) → Says c o P s (0 :: ks) out
  | empty {s u : State} {out : List (BitVec 8)} {ks : List Nat} : Go c s u → u.pc ∈ o.calls → o.asks u [] →
      (∀ v, o.back u v → v.mem = u.mem → v.r o.ans = 0 → Says c o P v ks out) → Says c o P s ks out
  | waited {s u : State} {out : List (BitVec 8)} {ks : List Nat} : Go c s u → u.pc ∈ o.calls → o.waits u →
      (∀ v, o.back u v → (∀ q : W, 8 ≤ (q - u.r o.sp).toNat → v.mem q = u.mem q) → Says c o P v ks out) → Says c o P s ks out

theorem Says.after {c : Code} {o : Os} {P : State → Prop} {s t : State} {ks : List Nat} {out : List (BitVec 8)} (g : Go c s t) (h : Says c o P t ks out) : Says c o P s ks out := by
  cases h with
  | done a b => exact .done (g.trans a) b
  | took a b d e f h => exact .took (g.trans a) b d e f h
  | full a b d h => exact .full (g.trans a) b d h
  | empty a b d h => exact .empty (g.trans a) b d h
  | waited a b d h => exact .waited (g.trans a) b d h

/-- Answers after which n bytes are taken, and not before the last of them. -/
inductive Fits : List Nat → Nat → Prop
  | nil : Fits [] 0
  | full {ks : List Nat} {n : Nat} : 0 < n → Fits ks n → Fits (0 :: ks) n
  | took {ks : List Nat} {k n : Nat} : 1 ≤ k → Fits ks n → Fits (k :: ks) (k + n)

theorem Fits.zero {ks : List Nat} {n : Nat} (h : Fits ks n) : n = 0 → ks = [] := by
  cases h with
  | nil => exact fun _ => rfl
  | full h _ => intro; omega
  | took h _ => intro; omega

/-- One loop of a piece: the call at `call`, the wait at `wait`, the end at `fin`. -/
structure Turns (c : Code) (o : Os) (call wait fin : Nat) : Prop where
  here : call ∈ o.calls ∧ wait ∈ o.calls
  more : ∀ s : State, s.pc = call + o.long → (0 : W).slt (s.r o.ans) = true → (s.r o.ans).ult (s.r o.len) = true → Reach c s call fun w =>
    w.r o.nr = o.no ∧ w.r o.fd = 1 ∧ w.r o.adr = s.r o.adr + s.r o.ans ∧ w.r o.len = s.r o.len - s.r o.ans ∧ w.r o.sp = s.r o.sp ∧ w.mem = s.mem ∧ Keeps o.all s w
  /-- all is taken, or the answer is an error: then no more is written -/
  over : ∀ s : State, s.pc = call + o.long → ((0 : W).slt (s.r o.ans) = true ∧ (s.r o.ans).ult (s.r o.len) = false ∨ (0 : W).slt (s.r o.ans) = false ∧ s.r o.ans ≠ 0 - 11) → Reach c s fin fun w =>
    w.r o.sp = s.r o.sp ∧ w.mem = s.mem ∧ Keeps o.all s w
  room : ∀ s : State, s.pc = call + o.long → s.r o.ans = 0 - 11 → Reach c s wait fun w =>
    o.waits w ∧ w.r o.k1 = s.r o.adr ∧ w.r o.k2 = s.r o.len ∧ w.r o.sp = s.r o.sp - o.down ∧ w.mem = st8 s.mem (s.r o.sp - o.down) 0x400000001 ∧ Keeps o.all s w
  again : ∀ s : State, s.pc = wait + o.long → Reach c s call fun w =>
    w.r o.nr = o.no ∧ w.r o.fd = 1 ∧ w.r o.adr = s.r o.k1 ∧ w.r o.len = s.r o.k2 ∧ w.r o.sp = s.r o.sp + o.down ∧ w.mem = s.mem ∧ Keeps o.all s w

/-- What a machine must be for that. -/
structure Os.fine (o : Os) : Prop where
  lost : ∀ q ∈ o.lost, q ∈ o.all
  kept : o.adr ∉ o.lost ∧ o.len ∉ o.lost ∧ o.sp ∉ o.lost ∧ o.k1 ∉ o.lost ∧ o.k2 ∉ o.lost
  down : o.down = 8 ∨ o.down = 16

/-- The memory but for the 16 bytes under p. -/
def Under (p : W) (m m' : Bytes) : Prop := ∀ q : W, 16 ≤ (q - (p - 16)).toNat → m' q = m q
theorem Under.trans {p : W} {m m' m'' : Bytes} (h : Under p m m') (g : Under p m' m'') : Under p m m'' := fun q hq => (g q hq).trans (h q hq)

theorem Holds.drop {m : Bytes} {a : W} {l : List (BitVec 8)} (h : Holds m a l) (n : Nat) : Holds m (a + BitVec.ofNat 64 n) (l.drop n) := by
  intro i hi
  simp only [List.length_drop] at hi
  have := h (n + i) (by omega)
  rw [List.getElem_drop, ← this]
  congr 1; simp [BitVec.ofNat_add, BitVec.add_assoc]

theorem holds_far {m m' : Bytes} {a p : W} {l : List (BitVec 8)} (h : Holds m a l) (u : Under p m m') (f : ∀ i < l.length, 16 ≤ (a + BitVec.ofNat 64 i - (p - 16)).toNat) : Holds m' a l :=
  fun i hi => (u _ (f i hi)).trans (h i hi)

theorem pos_slt {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 62) : (0 : W).slt (BitVec.ofNat 64 n) = true := by
  simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  split <;> split <;> simp <;> omega

theorem back_keeps {o : Os} (F : o.fine) {u v : State} (b : o.back u v) : Keeps o.all u v := fun q hq => b.2 q fun h => hq (F.lost q h)

/-- Whatever part the kernel takes each time and however often there is no room: the bytes taken are the text, all of it and each once, and then the program goes on at the end of the loop. -/
theorem writes_all {c : Code} {o : Os} {call wait fin : Nat} (F : o.fine) (T : Turns c o call wait fin) {P : State → Prop} {out : List (BitVec 8)} {ks2 : List Nat} :
    ∀ {ks : List Nat} {n : Nat}, Fits ks n → ∀ (s : State) (text : List (BitVec 8)), text.length = n → 0 < n → n < 2 ^ 62 → s.pc = call → o.asks s text →
      (∀ i < text.length, 16 ≤ (s.r o.adr + BitVec.ofNat 64 i - (s.r o.sp - 16)).toNat) →
      (∀ w : State, w.pc = fin → w.r o.sp = s.r o.sp → Under (s.r o.sp) s.mem w.mem → Keeps o.all s w → Says c o P w ks2 out) → Says c o P s (ks ++ ks2) (text ++ out) := by
  obtain ⟨kA, kL, kS, kK1, kK2⟩ := F.kept
  intro ks n f
  induction f with
  | nil => intro _ _ _ h; omega
  | @full ks n h0 f ih =>
    intro s text hl hn hb hp A far next
    refine .full (.refl _) (hp ▸ T.here.1) A fun v b bm ba => ?_
    obtain ⟨w, g, pw, w1, w2, w3, w4, w5, w6⟩ := T.room v (by rw [b.1, hp]) ba
    refine .after g (.waited (.refl _) (pw ▸ T.here.2) w1 fun v2 b2 bm2 => ?_)
    obtain ⟨x, g2, px, x1, x2, x3, x4, x5, x6, x7⟩ := T.again v2 (by rw [b2.1, pw])
    refine .after g2 ?_
    have e1 : x.r o.adr = s.r o.adr := by rw [x3, b2.2 _ kK1, w2, b.2 _ kA]
    have e2 : x.r o.len = s.r o.len := by rw [x4, b2.2 _ kK2, w3, b.2 _ kL]
    have e3 : x.r o.sp = s.r o.sp := by rw [x5, b2.2 _ kS, w4, b.2 _ kS]; exact BitVec.sub_add_cancel _ _
    have U : Under (s.r o.sp) s.mem x.mem := by
      intro q hq
      have d := F.down
      have w4' : w.r o.sp = s.r o.sp - o.down := by rw [w4, b.2 _ kS]
      rw [x6, bm2 q (by rw [w4']; rcases d with d | d <;> rw [d] <;> bv_omega), w5, st8_out (by rw [b.2 _ kS]; rcases d with d | d <;> rw [d] <;> bv_omega), bm]
    have K : Keeps o.all s x := (((back_keeps F b).trans w6).trans (back_keeps F b2)).trans x7
    refine ih x text hl hn hb px ⟨x1, x2, by rw [e2]; exact A.many, by rw [e1]; exact holds_far A.bytes U far⟩ (by rw [e1, e3]; exact far) fun y py y1 y2 y3 => ?_
    rw [e3] at y1 y2
    exact next y py y1 (U.trans y2) (K.trans y3)
  | @took ks k n h1 f ih =>
    intro s text hl hn hb hp A far next
    have hm := A.many
    have e : text ++ out = text.take k ++ (text.drop k ++ out) := by rw [← List.append_assoc, List.take_append_drop]
    rw [e]
    refine .took (.refl _) (hp ▸ T.here.1) A h1 (by omega) fun v b bm ba => ?_
    have pos : (0 : W).slt (v.r o.ans) = true := by rw [ba]; exact pos_slt h1 (by omega)
    have lv : v.r o.len = s.r o.len := b.2 _ kL
    have kn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    by_cases hz : n = 0
    · obtain rfl := f.zero hz
      subst hz
      obtain ⟨w, g, pw, w1, w2, w3⟩ := T.over v (by rw [b.1, hp]) (.inl ⟨pos, by simp only [BitVec.ult, lv, ba, decide_eq_false_iff_not]; omega⟩)
      rw [List.drop_eq_nil_of_le (by omega)]
      exact .after g (next w pw (w1.trans (b.2 _ kS)) (fun q _ => by rw [w2, bm]) ((back_keeps F b).trans w3))
    · obtain ⟨w, g, pw, w1, w2, w3, w4, w5, w6, w7⟩ := T.more v (by rw [b.1, hp]) pos (by simp only [BitVec.ult, lv, ba, decide_eq_true_eq]; omega)
      rw [b.2 _ kA, ba] at w3
      rw [lv, ba] at w4
      rw [b.2 _ kS] at w5
      rw [bm] at w6
      have K : Keeps o.all s w := (back_keeps F b).trans w7
      refine .after g (ih w (text.drop k) (by simp only [List.length_drop]; omega) (by omega) (by omega) pw ⟨w1, w2, ?_, by rw [w3, w6]; exact A.bytes.drop k⟩ (fun i hi => ?_) fun y py y1 y2 y3 => ?_)
      · rw [w4, List.length_drop, ← hm, BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega), kn]
      · simp only [List.length_drop] at hi
        have := far (k + i) (by omega)
        rw [w3, w5, BitVec.add_assoc, ← BitVec.ofNat_add]; exact this
      · rw [w5] at y1 y2; rw [w6] at y2
        exact next y py y1 y2 (K.trans y3)

/-- The same, for a text that may be empty. -/
theorem writes_any {c : Code} {o : Os} {call wait fin : Nat} (F : o.fine) (T : Turns c o call wait fin) {P : State → Prop} {out : List (BitVec 8)} {ks ks2 : List Nat} {s : State} {text : List (BitVec 8)}
    (f : Fits ks text.length) (hb : text.length < 2 ^ 62) (hp : s.pc = call) (A : o.asks s text) (far : ∀ i < text.length, 16 ≤ (s.r o.adr + BitVec.ofNat 64 i - (s.r o.sp - 16)).toNat)
    (next : ∀ w : State, w.pc = fin → w.r o.sp = s.r o.sp → Under (s.r o.sp) s.mem w.mem → Keeps o.all s w → Says c o P w ks2 out) : Says c o P s (ks ++ ks2) (text ++ out) := by
  by_cases h : 0 < text.length
  · exact writes_all F T f s text rfl h hb hp A far next
  · obtain rfl := f.zero (by omega)
    obtain rfl := List.eq_nil_of_length_eq_zero (show text.length = 0 by omega)
    refine .empty (.refl _) (hp ▸ T.here.1) A fun v b bm ba => ?_
    obtain ⟨w, g, pw, w1, w2, w3⟩ := T.over v (by rw [b.1, hp]) (.inr (by rw [ba]; decide))
    exact .after g (next w pw (w1.trans (b.2 _ F.kept.2.2.1)) (fun q _ => by rw [w2, bm]) ((back_keeps F b).trans w3))

theorem number_far {a s : W} {n i : Nat} (hn : n ≤ 22) (h : a = s - BitVec.ofNat 64 n) (hi : i < n) : 16 ≤ (a + BitVec.ofNat 64 i - (s - 32 - 16)).toNat := by subst h; bv_omega
theorem line_far (s : W) (i : Nat) (hi : i < 1) : 16 ≤ (s - 16 + BitVec.ofNat 64 i - (s - 16 - 16)).toNat := by obtain rfl : i = 0 := by omega
                                                                                                                bv_omega
theorem under_48 {s q : W} (h : 48 ≤ (q - (s - 48)).toNat) : 32 ≤ (q - (s - 32)).toNat ∧ 16 ≤ (q - (s - 32 - 16)).toNat := by constructor <;> bv_omega
theorem under_32 {s q : W} (h : 32 ≤ (q - (s - 32)).toNat) : 16 ≤ (q - (s - 16)).toNat ∧ q ≠ s - 16 ∧ 16 ≤ (q - (s - 16 - 16)).toNat := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega
theorem no_room {x : W} (h : x = 0 - 11) : (0 : W).slt x = false := by subst h; decide
theorem not_eleven {x : W} (h : x ≠ 0 - 11) : x + 11 ≠ 0 := fun g => h (by bv_omega)
theorem one34 : ((1 : W) <<< 34) + 1 = 0x400000001 := by decide
theorem eleven : (0 : W) - 11 = 18446744073709551605 := by decide

end Ki.Vec
