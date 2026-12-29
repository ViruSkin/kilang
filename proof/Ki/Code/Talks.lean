import Ki.Code.PrintX86
import Ki.Code.PrintArm
import Ki.Code.PrintRv
/-!
A run of a piece that prints, whatever the kernel answers, errors too: from the first byte to the last, with what the kernel took on the way (`Talks`). It comes back with the stack and the
registers as they must be; what the kernel took is the line, or, if one of its answers was an error, a part of it.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-- An answer of the kernel to the call made at u: the state v after it, the bytes that it took; and whether it was an error (or nothing taken of something) after which no more is asked. -/
inductive Answers (o : Os) (u v : State) : List (BitVec 8) → Bool → Prop
  | took (n : Nat) : u.r o.nr = o.no → u.r o.fd = 1 → o.back u v → v.mem = u.mem → v.r o.ans = BitVec.ofNat 64 n → n ≤ (u.r o.len).toNat →
      Answers o u v ((List.range n).map fun i => u.mem (u.r o.adr + BitVec.ofNat 64 i)) (n == 0 && (u.r o.len).toNat != 0)
  | full : u.r o.nr = o.no → u.r o.fd = 1 → o.back u v → v.mem = u.mem → v.r o.ans = 0 - 11 → Answers o u v [] false
  | error : u.r o.nr = o.no → u.r o.fd = 1 → o.back u v → v.mem = u.mem → (v.r o.ans).slt 0 = true → v.r o.ans ≠ 0 - 11 → Answers o u v [] true
  | waited : o.waits u → o.back u v → (∀ q : W, 8 ≤ (q - u.r o.sp).toNat → v.mem q = u.mem q) → Answers o u v [] false

/-- From s the piece comes to its end e in the state t, with n calls of the kernel, which took `out` in all; the last is true if one of the answers was an error. -/
inductive Talks (c : Code) (o : Os) (e : Nat) : Nat → State → List (BitVec 8) → Bool → State → Prop
  | done {s t : State} : Go c s t → t.pc = e → Talks c o e 0 s [] false t
  | call {n : Nat} {s u v t : State} {out out' : List (BitVec 8)} {b b' : Bool} : Go c s u → u.pc ∈ o.calls → Answers o u v out b → Talks c o e n v out' b' t →
      Talks c o e (n + 1) s (out ++ out') (b || b') t

/-- Where the piece goes no further by itself: its end, and the calls. -/
def Rest (c : Code) (o : Os) (e : Nat) : Prop :=
  (∀ p ∈ e :: o.calls, p ≠ halted ∧ (c.at p = none ∨ ∃ f, c.at p = some f ∧ ∀ s, (f s).pc = halted)) ∧ c.at halted = none ∧ e ∉ o.calls

theorem run_none {c : Code} {s : State} (h : c.at s.pc = none) : ∀ m, run c m s = s := by intro m; cases m <;> simp only [run, h]

variable {c : Code} {o : Os} {e : Nat}

theorem Rest.stays (R : Rest c o e) {s : State} (hs : s.pc ∈ e :: o.calls) (m : Nat) : run c m s = s ∨ (run c m s).pc = halted := by
  cases m with
  | zero => exact .inl rfl
  | succ m =>
    rcases (R.1 _ hs).2 with h | ⟨f, h, g⟩
    · exact .inl (run_none h _)
    · right
      simp only [run, h]
      rw [run_none (by rw [g]; exact R.2.1), g]
theorem Rest.one (R : Rest c o e) {s u v : State} (g : Go c s u) (h : Go c s v) (hu : u.pc ∈ e :: o.calls) (hv : v.pc ∈ e :: o.calls) : u = v := by
  obtain ⟨n, g⟩ := g
  obtain ⟨m, h⟩ := h
  rcases Nat.le_total n m with l | l
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [run_add, g] at h
    rcases R.stays hu d with x | x
    · rw [← h, x]
    · rw [h] at x; exact absurd x (R.1 _ hv).1
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [run_add, h] at g
    rcases R.stays hv d with x | x
    · rw [← g, x]
    · rw [g] at x; exact absurd x (R.1 _ hu).1

/-- Go on from where the run comes by. -/
theorem Talks.skip (R : Rest c o e) {n : Nat} {s w t : State} {out : List (BitVec 8)} {b : Bool} (T : Talks c o e n s out b t) (g : Go c s w) (hw : w.pc ∈ e :: o.calls) : Talks c o e n w out b t := by
  cases T with
  | done h ht => obtain rfl := R.one h g (by rw [ht]; exact List.mem_cons_self ..) hw; exact .done (.refl _) ht
  | call h hu a T => obtain rfl := R.one h g (List.mem_cons_of_mem _ hu) hw; exact .call (.refl _) hu a T
/-- At a call, a call is made. -/
theorem Talks.asks (R : Rest c o e) {n : Nat} {s t : State} {out : List (BitVec 8)} {b : Bool} (T : Talks c o e n s out b t) (hs : s.pc ∈ o.calls) :
    ∃ m v out1 out2 b1 b2, n = m + 1 ∧ Answers o s v out1 b1 ∧ Talks c o e m v out2 b2 t ∧ out = out1 ++ out2 ∧ b = (b1 || b2) := by
  cases T with
  | done h ht => obtain rfl := R.one h (.refl _) (by rw [ht]; exact List.mem_cons_self ..) (List.mem_cons_of_mem _ hs); exact absurd (ht ▸ hs) R.2.2
  | call h hu a T => obtain rfl := R.one h (.refl _) (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hs); exact ⟨_, _, _, _, _, _, rfl, a, T, rfl, rfl⟩
/-- At the end nothing more is. -/
theorem Talks.ends (R : Rest c o e) {n : Nat} {s w t : State} {out : List (BitVec 8)} {b : Bool} (T : Talks c o e n s out b t) (g : Go c s w) (hw : w.pc = e) : t = w ∧ out = [] ∧ b = false := by
  cases T with
  | done h ht => exact ⟨R.one h g (by rw [ht]; exact List.mem_cons_self ..) (by rw [hw]; exact List.mem_cons_self ..), rfl, rfl⟩
  | call h hu a T =>
    obtain rfl := R.one h g (List.mem_cons_of_mem _ hu) (by rw [hw]; exact List.mem_cons_self ..)
    exact absurd (hw ▸ hu) R.2.2

theorem taken {m : Bytes} {a : W} {l : List (BitVec 8)} (h : Holds m a l) {n : Nat} (hn : n ≤ l.length) : ((List.range n).map fun i => m (a + BitVec.ofNat 64 i)) = l.take n := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, List.getElem_take, h i (by omega)]

theorem slt_pos {x : W} (h : x.slt 0 = true) : (0 : W).slt x = false := by
  simp only [BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega

/-- One loop of a piece: from its call on the kernel takes the text, or, if there is an error, the first part of it; and then the piece is at the end of the loop. -/
theorem loop_talks {call wait fin : Nat} (F : o.fine) (R : Rest c o e) (T : Turns c o call wait fin) (no : o.no ≠ o.poll) {t : State} :
    ∀ (n : Nat) {s : State} {text out : List (BitVec 8)} {b : Bool}, Talks c o e n s out b t → s.pc = call → o.asks s text → text.length < 2 ^ 62 →
      (∀ i < text.length, 16 ≤ (s.r o.adr + BitVec.ofNat 64 i - (s.r o.sp - 16)).toNat) →
      ∃ m w v out1 out2 b1 b2, Go c v w ∧ Talks c o e m v out2 b2 t ∧ out = out1 ++ out2 ∧ b = (b1 || b2) ∧ out1.Sublist text ∧ (b1 = false → out1 = text) ∧
        w.pc = fin ∧ w.r o.sp = s.r o.sp ∧ Under (s.r o.sp) s.mem w.mem ∧ Keeps o.all s w := by
  obtain ⟨kA, kL, kS, kK1, kK2⟩ := F.kept
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s text out b D hp A hb far
  obtain ⟨m, v, out1, out2, b1, b2, rfl, a, N, rfl, rfl⟩ := D.asks R (hp ▸ T.here.1)
  have hm : (s.r o.len).toNat = text.length := A.many
  cases a with
  | took k _ _ bk bm ba hk =>
    rw [taken A.bytes (by omega)]
    have lv : v.r o.len = s.r o.len := bk.2 _ kL
    have kn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    by_cases h0 : k = 0
    · subst h0
      obtain ⟨w, g, pw, w1, w2, w3⟩ := T.over v (by rw [bk.1, hp]) (.inr (by rw [ba]; decide))
      refine ⟨m, w, v, _, out2, _, b2, g, N, rfl, rfl, List.nil_sublist _, ?_, pw, w1.trans (bk.2 _ kS), fun q _ => by rw [w2, bm], (back_keeps F bk).trans w3⟩
      intro h
      simp only [beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq, hm] at h
      rw [List.eq_nil_of_length_eq_zero h]; rfl
    have pos : (0 : W).slt (v.r o.ans) = true := by rw [ba]; exact pos_slt (by omega) (by omega)
    have nf : (k == 0 && (s.r o.len).toNat != 0) = false := by simp [h0]
    rw [nf, Bool.false_or]
    by_cases hz : k = text.length
    · obtain ⟨w, g, pw, w1, w2, w3⟩ := T.over v (by rw [bk.1, hp]) (.inl ⟨pos, by simp only [BitVec.ult, lv, ba, decide_eq_false_iff_not]; omega⟩)
      exact ⟨m, w, v, _, out2, false, b2, g, N, rfl, rfl, List.take_sublist _ _, fun _ => List.take_of_length_le (by omega), pw, w1.trans (bk.2 _ kS), fun q _ => by rw [w2, bm], (back_keeps F bk).trans w3⟩
    · obtain ⟨w, g, pw, w1, w2, w3, w4, w5, w6, w7⟩ := T.more v (by rw [bk.1, hp]) pos (by simp only [BitVec.ult, lv, ba, decide_eq_true_eq]; omega)
      rw [bk.2 _ kA, ba] at w3
      rw [lv, ba] at w4
      rw [bk.2 _ kS] at w5
      rw [bm] at w6
      obtain ⟨m', y, v', p1, p2, c1, c2, g', D', e1, e2, e3, e4, y1, y2, y3, y4⟩ := ih m (by omega) (N.skip R g (by rw [pw]; exact List.mem_cons_of_mem _ T.here.1)) pw
        (text := text.drop k) ⟨w1, w2, by rw [w4, List.length_drop, ← hm, BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega), kn], by rw [w3, w6]; exact A.bytes.drop k⟩
        (by simp only [List.length_drop]; omega) (fun i hi => by
          simp only [List.length_drop] at hi
          have := far (k + i) (by omega)
          rw [w3, w5, BitVec.add_assoc, ← BitVec.ofNat_add]; exact this)
      rw [w5] at y2 y3; rw [w6] at y3
      refine ⟨m', y, v', text.take k ++ p1, p2, c1, c2, g', D', by rw [e1, List.append_assoc], e2, ?_, fun h => by rw [e4 h, List.take_append_drop], y1, y2, y3, ((back_keeps F bk).trans w7).trans y4⟩
      have := (List.Sublist.refl (text.take k)).append e3
      rwa [List.take_append_drop] at this
  | error _ _ bk bm ba ba' =>
    obtain ⟨w, g, pw, w1, w2, w3⟩ := T.over v (by rw [bk.1, hp]) (.inr ⟨slt_pos ba, ba'⟩)
    exact ⟨m, w, v, [], out2, true, b2, g, N, rfl, rfl, List.nil_sublist _, fun h => absurd h (by decide), pw, w1.trans (bk.2 _ kS), fun q _ => by rw [w2, bm], (back_keeps F bk).trans w3⟩
  | waited hw => exact absurd (A.call.symm.trans hw.call) no
  | full _ _ bk bm ba =>
    obtain ⟨w, g, pw, w1, w2, w3, w4, w5, w6⟩ := T.room v (by rw [bk.1, hp]) ba
    obtain ⟨m1, v2, q1, q2, c1, c2, hm1, a2, D2, e1, e2⟩ := (N.skip R g (by rw [pw]; exact List.mem_cons_of_mem _ T.here.2)).asks R (pw ▸ T.here.2)
    cases a2 with
    | took k h => exact absurd (h.symm.trans w1.call) no
    | error h => exact absurd (h.symm.trans w1.call) no
    | full h => exact absurd (h.symm.trans w1.call) no
    | waited _ bk2 bm2 =>
      obtain ⟨x, g2, px, x1, x2, x3, x4, x5, x6, x7⟩ := T.again v2 (by rw [bk2.1, pw])
      have E1 : x.r o.adr = s.r o.adr := by rw [x3, bk2.2 _ kK1, w2, bk.2 _ kA]
      have E2 : x.r o.len = s.r o.len := by rw [x4, bk2.2 _ kK2, w3, bk.2 _ kL]
      have E3 : x.r o.sp = s.r o.sp := by rw [x5, bk2.2 _ kS, w4, bk.2 _ kS]; exact BitVec.sub_add_cancel _ _
      have U : Under (s.r o.sp) s.mem x.mem := by
        intro q hq
        have d := F.down
        have w4' : w.r o.sp = s.r o.sp - o.down := by rw [w4, bk.2 _ kS]
        rw [x6, bm2 q (by rw [w4']; rcases d with d | d <;> rw [d] <;> bv_omega), w5, st8_out (by rw [bk.2 _ kS]; rcases d with d | d <;> rw [d] <;> bv_omega), bm]
      have K : Keeps o.all s x := (((back_keeps F bk).trans w6).trans (back_keeps F bk2)).trans x7
      obtain ⟨m', y, v', p1, p2, d1, d2, g', D', f1, f2, f3, f4, y1, y2, y3, y4⟩ := ih m1 (by omega) (D2.skip R g2 (by rw [px]; exact List.mem_cons_of_mem _ T.here.1)) px
        (text := text) ⟨x1, x2, by rw [E2]; exact A.many, by rw [E1]; exact holds_far A.bytes U far⟩ hb (by rw [E1, E3]; exact far)
      rw [E3] at y2 y3
      exact ⟨m', y, v', p1, p2, d1, d2, g', D', by rw [e1, f1]; rfl, by rw [e2, f2]; rfl, f3, f4, y1, y2, U.trans y3, K.trans y4⟩

/-- What a piece that prints has done where it ends: the kernel took the line, or some of it if there was an error; the stack pointer is as it was, and so are the registers but for `all`, and
the memory but for n bytes under the stack pointer. -/
structure Printed (o : Os) (n : W) (s t : State) (text out : List (BitVec 8)) (b : Bool) : Prop where
  part : out.Sublist text
  whole : b = false → out = text
  sp : t.r o.sp = s.r o.sp
  mem : ∀ q : W, n.toNat ≤ (q - (s.r o.sp - n)).toNat → t.mem q = s.mem q
  keeps : Keeps o.all s t

theorem number_talks {call wait fin : Nat} (F : o.fine) (R : Rest c o e) (T : Turns c o call wait fin) (no : o.no ≠ o.poll) (spa : o.sp ∈ o.all) {n : Nat} {s t : State} {text out : List (BitVec 8)} {b : Bool}
    (H : Reach c s call fun w => o.asks w text ∧ w.r o.sp = s.r o.sp - 32 ∧ (∀ q : W, 32 ≤ (q - (s.r o.sp - 32)).toNat → w.mem q = s.mem q) ∧ Keeps o.all s w ∧
      w.r o.adr = s.r o.sp - BitVec.ofNat 64 text.length ∧ text.length ≤ 22)
    (En : ∀ w, w.pc = fin → Reach c w e fun x => x.r o.sp = w.r o.sp + 32 ∧ x.mem = w.mem ∧ Keeps [o.sp] w x) (D : Talks c o e n s out b t) : t.pc = e ∧ Printed o 48 s t text out b := by
  obtain ⟨u, g, pu, A, u1, u2, u3, u4, u5⟩ := H
  obtain ⟨m, w, v, p1, p2, b1, b2, g2, N, rfl, rfl, h1, h2, pw, w1, w2, w3⟩ := loop_talks F R T no n (D.skip R g (by rw [pu]; exact List.mem_cons_of_mem _ T.here.1)) pu A (by omega)
    fun i hi => by rw [u1]; exact number_far u5 u4 hi
  obtain ⟨x, g3, px, x1, x2, x3⟩ := En w pw
  obtain ⟨rfl, rfl, rfl⟩ := N.ends R (g2.trans g3) px
  refine ⟨px, by rw [List.append_nil]; exact h1, fun h => by rw [List.append_nil]; exact h2 (by simpa using h), ?_, fun q hq => ?_, (u3.trans w3).trans (x3.mono fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact spa)⟩
  · rw [x1, w1, u1]; exact BitVec.sub_add_cancel _ _
  · have ⟨q1, q2⟩ := under_48 hq
    rw [x2, w2 q (by rw [u1]; exact q2), u2 q q1]

theorem string_talks {call wait fin call2 wait2 fin2 : Nat} (F : o.fine) (R : Rest c o e) (T : Turns c o call wait fin) (T2 : Turns c o call2 wait2 fin2) (no : o.no ≠ o.poll) (spa : o.sp ∈ o.all)
    {L : List Nat} (hL : ∀ q ∈ L, q ∈ o.all) (spL : o.sp ∉ L) {a : W} {n : Nat} {s t : State} {text out : List (BitVec 8)} {b : Bool} (hb : text.length < 2 ^ 62)
    (far : ∀ i < text.length, 16 ≤ (a + BitVec.ofNat 64 i - (s.r o.sp - 16)).toNat)
    (H : Reach c s call fun w => o.asks w text ∧ w.mem = s.mem ∧ Keeps L s w ∧ w.r o.adr = a)
    (Li : ∀ w, w.pc = fin → Reach c w call2 fun x => o.asks x [10] ∧ x.r o.sp = w.r o.sp - 16 ∧ (∀ q : W, q ≠ w.r o.sp - 16 → x.mem q = w.mem q) ∧ Keeps o.all w x ∧ x.r o.adr = w.r o.sp - 16)
    (En : ∀ w, w.pc = fin2 → Reach c w e fun x => x.r o.sp = w.r o.sp + 16 ∧ x.mem = w.mem ∧ Keeps [o.sp] w x) (D : Talks c o e n s out b t) : t.pc = e ∧ Printed o 32 s t (text ++ [10]) out b := by
  obtain ⟨u, g, pu, A, u1, u2, u3⟩ := H
  have sp1 : u.r o.sp = s.r o.sp := u2 _ spL
  obtain ⟨m, w, v, p1, p2, b1, b2, g2, N, rfl, rfl, h1, h2, pw, w1, w2, w3⟩ := loop_talks F R T no n (D.skip R g (by rw [pu]; exact List.mem_cons_of_mem _ T.here.1)) pu A hb
    fun i hi => by rw [sp1, u3]; exact far i hi
  obtain ⟨x, g3, px, B, x1, x2, x3, x4⟩ := Li w pw
  have w1 : w.r o.sp = s.r o.sp := w1.trans sp1
  rw [w1] at x1 x2 x4
  rw [sp1] at w2
  obtain ⟨m', y, v', q1, q2, c1, c2, g4, N', rfl, rfl, i1, i2, py, y1, y2, y3⟩ := loop_talks F R T2 no m (N.skip R (g2.trans g3) (by rw [px]; exact List.mem_cons_of_mem _ T2.here.1)) px B (by decide)
    fun i hi => by rw [x1, x4]; exact line_far _ i hi
  obtain ⟨z, g5, pz, z1, z2, z3⟩ := En y py
  obtain ⟨rfl, rfl, rfl⟩ := N'.ends R (g4.trans g5) pz
  refine ⟨pz, by rw [List.append_nil]; exact h1.append i1, fun h => ?_, ?_, fun q hq => ?_,
    ((((u2.mono hL).trans w3).trans x3).trans y3).trans (z3.mono fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact spa)⟩
  · simp only [Bool.or_false, Bool.or_eq_false_iff] at h
    rw [List.append_nil, h2 h.1, i2 h.2]
  · rw [z1, y1, x1]; exact BitVec.sub_add_cancel _ _
  · have ⟨q1, q2, q3⟩ := under_32 hq
    rw [z2, y2 q (by rw [x1]; exact q3), x2 q q2, w2 q q1, u1]

/-- The same machine, for a piece whose calls stand there. -/
def Os.on (o : Os) (l : List Nat) : Os := { o with calls := l }

theorem Turns.on {c : Code} {o : Os} {call wait fin : Nat} {l : List Nat} (T : Turns c o call wait fin) (h : call ∈ l ∧ wait ∈ l) : Turns c (o.on l) call wait fin :=
  { here := h, more := T.more, over := T.over, room := fun s h1 h2 => have ⟨w, g, p, a, r⟩ := T.room s h1 h2; ⟨w, g, p, ⟨a.call, a.one, a.what⟩, r⟩, again := T.again }

/-- `Rest` of a list of instructions, looked up. -/
theorem rest_of (h1 : ((e :: o.calls).all fun p => p != halted) = true) (h2 : c.at halted = none) (h3 : e ∉ o.calls) (h4 : ∀ p ∈ e :: o.calls, c.at p = none ∨ ∃ f, c.at p = some f ∧ ∀ s, (f s).pc = halted) :
    Rest c o e := ⟨fun p hp => ⟨by have := List.all_eq_true.1 h1 p hp; simpa using this, h4 p hp⟩, h2, h3⟩

theorem printU64X_rest : Rest printU64X (osX.on [65, 113]) 139 := rest_of (by decide) rfl (by decide) (by
  intro p hp
  simp only [osX, Os.on, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr ⟨_, rfl, fun _ => rfl⟩)
theorem printU64X_talks {n : Nat} {s t : State} {out : List (BitVec 8)} {b : Bool} (hp : s.pc = 0) (D : Talks printU64X (osX.on [65, 113]) 139 n s out b t) : t.pc = 139 ∧ Printed (osX.on [65, 113]) 48 s t (line ((s.r 0).toNat : Int)) out b :=
  number_talks (show (osX.on [65, 113]).fine from ⟨osX_fine.lost, osX_fine.kept, osX_fine.down⟩) printU64X_rest (printU64X_turns.on (by decide)) (by decide) (by decide) (printU64X_asks s hp) (fun w pw => printU64X_ends w pw) D
theorem printI64X_rest : Rest printI64X (osX.on [78, 126]) 152 := rest_of (by decide) rfl (by decide) (by
  intro p hp
  simp only [osX, Os.on, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr ⟨_, rfl, fun _ => rfl⟩)
theorem printI64X_talks {n : Nat} {s t : State} {out : List (BitVec 8)} {b : Bool} (hp : s.pc = 0) (D : Talks printI64X (osX.on [78, 126]) 152 n s out b t) : t.pc = 152 ∧ Printed (osX.on [78, 126]) 48 s t (line (s.r 0).toInt) out b :=
  number_talks (show (osX.on [78, 126]).fine from ⟨osX_fine.lost, osX_fine.kept, osX_fine.down⟩) printI64X_rest (printI64X_turns.on (by decide)) (by decide) (by decide) (printI64X_asks s hp) (fun w pw => printI64X_ends w pw) D
theorem printStrX_rest : Rest printStrX (osX.on [17, 65, 113, 161]) 187 := rest_of (by decide) rfl (by decide) (by
  intro p hp
  simp only [osX, Os.on, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr ⟨_, rfl, fun _ => rfl⟩)
theorem printStrX_talks {n : Nat} {s t : State} {out text : List (BitVec 8)} {b : Bool} (hp : s.pc = 0) (h : Holds s.mem (s.r 0 + 8) text) (hl : (wd s.mem (s.r 0)).toNat = text.length) (hb : text.length < 2 ^ 62)
    (far : ∀ i < text.length, 16 ≤ (s.r 0 + 8 + BitVec.ofNat 64 i - (s.r 4 - 16)).toNat) (D : Talks printStrX (osX.on [17, 65, 113, 161]) 187 n s out b t) : t.pc = 187 ∧ Printed (osX.on [17, 65, 113, 161]) 32 s t (text ++ [10]) out b :=
  string_talks (show (osX.on [17, 65, 113, 161]).fine from ⟨osX_fine.lost, osX_fine.kept, osX_fine.down⟩) printStrX_rest (printStrX_turns.on (by decide)) (printStrX_turns1.on (by decide)) (by decide) (by decide) (by decide) (by decide) hb far (printStrX_asks s hp text h hl) (fun w pw => printStrX_line w pw) (fun w pw => printStrX_ends w pw) D
theorem printU64A_rest : Rest printU64A (osA.on [88, 152]) 188 := rest_of (by decide) rfl (by decide) (by
  intro p hp
  simp only [osA, Os.on, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr ⟨_, rfl, fun _ => rfl⟩)
theorem printU64A_talks {n : Nat} {s t : State} {out : List (BitVec 8)} {b : Bool} (hp : s.pc = 0) (D : Talks printU64A (osA.on [88, 152]) 188 n s out b t) : t.pc = 188 ∧ Printed (osA.on [88, 152]) 48 s t (line ((s.r 0).toNat : Int)) out b :=
  number_talks (show (osA.on [88, 152]).fine from ⟨osA_fine.lost, osA_fine.kept, osA_fine.down⟩) printU64A_rest (printU64A_turns.on (by decide)) (by decide) (by decide) (printU64A_asks s hp) (fun w pw => printU64A_ends w pw) D
theorem printI64A_rest : Rest printI64A (osA.on [104, 168]) 204 := rest_of (by decide) rfl (by decide) (by
  intro p hp
  simp only [osA, Os.on, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr ⟨_, rfl, fun _ => rfl⟩)
theorem printI64A_talks {n : Nat} {s t : State} {out : List (BitVec 8)} {b : Bool} (hp : s.pc = 0) (D : Talks printI64A (osA.on [104, 168]) 204 n s out b t) : t.pc = 204 ∧ Printed (osA.on [104, 168]) 48 s t (line (s.r 0).toInt) out b :=
  number_talks (show (osA.on [104, 168]).fine from ⟨osA_fine.lost, osA_fine.kept, osA_fine.down⟩) printI64A_rest (printI64A_turns.on (by decide)) (by decide) (by decide) (printI64A_asks s hp) (fun w pw => printI64A_ends w pw) D
theorem printStrA_rest : Rest printStrA (osA.on [16, 80, 140, 204]) 240 := rest_of (by decide) rfl (by decide) (by
  intro p hp
  simp only [osA, Os.on, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr ⟨_, rfl, fun _ => rfl⟩)
theorem printStrA_talks {n : Nat} {s t : State} {out text : List (BitVec 8)} {b : Bool} (hp : s.pc = 0) (h : Holds s.mem (s.r 0 + 8) text) (hl : (wd s.mem (s.r 0)).toNat = text.length) (hb : text.length < 2 ^ 62)
    (far : ∀ i < text.length, 16 ≤ (s.r 0 + 8 + BitVec.ofNat 64 i - (s.r 31 - 16)).toNat) (D : Talks printStrA (osA.on [16, 80, 140, 204]) 240 n s out b t) : t.pc = 240 ∧ Printed (osA.on [16, 80, 140, 204]) 32 s t (text ++ [10]) out b :=
  string_talks (show (osA.on [16, 80, 140, 204]).fine from ⟨osA_fine.lost, osA_fine.kept, osA_fine.down⟩) printStrA_rest (printStrA_turns.on (by decide)) (printStrA_turns1.on (by decide)) (by decide) (by decide) (by decide) (by decide) hb far (printStrA_asks s hp text h hl) (fun w pw => printStrA_line w pw) (fun w pw => printStrA_ends w pw) D
theorem printU64R_rest : Rest printU64R (osR.on [84, 152]) 192 := rest_of (by decide) rfl (by decide) (by
  intro p hp
  simp only [osR, Os.on, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr ⟨_, rfl, fun _ => rfl⟩)
theorem printU64R_talks {n : Nat} {s t : State} {out : List (BitVec 8)} {b : Bool} (hp : s.pc = 0) (D : Talks printU64R (osR.on [84, 152]) 192 n s out b t) : t.pc = 192 ∧ Printed (osR.on [84, 152]) 48 s t (line ((s.r 10).toNat : Int)) out b :=
  number_talks (show (osR.on [84, 152]).fine from ⟨osR_fine.lost, osR_fine.kept, osR_fine.down⟩) printU64R_rest (printU64R_turns.on (by decide)) (by decide) (by decide) (printU64R_asks s hp) (fun w pw => printU64R_ends w pw) D
theorem printI64R_rest : Rest printI64R (osR.on [96, 164]) 204 := rest_of (by decide) rfl (by decide) (by
  intro p hp
  simp only [osR, Os.on, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr ⟨_, rfl, fun _ => rfl⟩)
theorem printI64R_talks {n : Nat} {s t : State} {out : List (BitVec 8)} {b : Bool} (hp : s.pc = 0) (D : Talks printI64R (osR.on [96, 164]) 204 n s out b t) : t.pc = 204 ∧ Printed (osR.on [96, 164]) 48 s t (line (s.r 10).toInt) out b :=
  number_talks (show (osR.on [96, 164]).fine from ⟨osR_fine.lost, osR_fine.kept, osR_fine.down⟩) printI64R_rest (printI64R_turns.on (by decide)) (by decide) (by decide) (printI64R_asks s hp) (fun w pw => printI64R_ends w pw) D
theorem printStrR_rest : Rest printStrR (osR.on [16, 84, 148, 216]) 256 := rest_of (by decide) rfl (by decide) (by
  intro p hp
  simp only [osR, Os.on, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr ⟨_, rfl, fun _ => rfl⟩)
theorem printStrR_talks {n : Nat} {s t : State} {out text : List (BitVec 8)} {b : Bool} (hp : s.pc = 0) (h : Holds s.mem (s.r 10 + 8) text) (hl : (wd s.mem (s.r 10)).toNat = text.length) (hb : text.length < 2 ^ 62)
    (far : ∀ i < text.length, 16 ≤ (s.r 10 + 8 + BitVec.ofNat 64 i - (s.r 2 - 16)).toNat) (D : Talks printStrR (osR.on [16, 84, 148, 216]) 256 n s out b t) : t.pc = 256 ∧ Printed (osR.on [16, 84, 148, 216]) 32 s t (text ++ [10]) out b :=
  string_talks (show (osR.on [16, 84, 148, 216]).fine from ⟨osR_fine.lost, osR_fine.kept, osR_fine.down⟩) printStrR_rest (printStrR_turns.on (by decide)) (printStrR_turns1.on (by decide)) (by decide) (by decide) (by decide) (by decide) hb far (printStrR_asks s hp text h hl) (fun w pw => printStrR_line w pw) (fun w pw => printStrR_ends w pw) D

end Ki.Vec
