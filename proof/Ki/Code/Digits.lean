import Ki.Code.Walk
/-!
A number written in decimal: the digits are put into memory from the last one on, going down. This part is the same for the three machines (`Print.lean` has their instructions).
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-- The digits of n, as the characters 0 to 9. -/
def digits (n : Nat) : List (BitVec 8) := if n < 10 then [BitVec.ofNat 8 (48 + n)] else digits (n / 10) ++ [BitVec.ofNat 8 (48 + n % 10)]
/-- The line for a number: minus if it is below 0, its digits, the end of the line. -/
def line (i : Int) : List (BitVec 8) := (if i < 0 then [45] else []) ++ digits i.natAbs ++ [10]

/-- The bytes of l stand at a. -/
def Holds (m : Bytes) (a : W) (l : List (BitVec 8)) : Prop := ∀ i (h : i < l.length), m (a + BitVec.ofNat 64 i) = l[i]

theorem Holds.cons {m : Bytes} {a : W} {l : List (BitVec 8)} {x : BitVec 8} (H : Holds m a l) (hl : l.length < 2 ^ 63) : Holds (st1 m (a - 1) x) (a - 1) (x :: l) := by
  intro i hi
  simp only [List.length_cons] at hi
  cases i with
  | zero => simp [st1]
  | succ i =>
    have := H i (by omega)
    simp only [st1, List.getElem_cons_succ]
    rw [ite_eq_right (by bv_omega), ← this]
    congr 1; bv_omega

theorem digits_length : ∀ (k n : Nat), n < 10 ^ (k + 1) → (digits n).length ≤ k + 1
  | 0, n, h => by unfold digits; rw [ite_eq_left (by omega)]; simp
  | k + 1, n, h => by
    unfold digits
    split
    · simp
    · have := digits_length k (n / 10) (by rw [Nat.pow_succ] at h; omega)
      simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- The loop: `body` is what one turn does. -/
theorem digits_loop {c : Code} {head out a p t : Nat} {L : List Nat} (tl : t ∉ L)
    (body : ∀ s : State, s.pc = head → s.r t = 10 → Reach c s (if s.r a / 10 = 0 then out else head) fun u =>
      u.r a = s.r a / 10 ∧ u.r p = s.r p - 1 ∧ u.mem = st1 s.mem (s.r p - 1) (BitVec.ofNat 8 (48 + (s.r a).toNat % 10)) ∧ Keeps L s u) :
    ∀ (k : Nat) (s : State) (l : List (BitVec 8)), s.pc = head → s.r t = 10 → (s.r a).toNat < 10 ^ (k + 1) → l.length + k < 2 ^ 32 → Holds s.mem (s.r p) l →
      Reach c s out fun u => u.r p = s.r p - BitVec.ofNat 64 (digits (s.r a).toNat).length ∧ Holds u.mem (u.r p) (digits (s.r a).toNat ++ l) ∧
        (∀ q : W, (digits (s.r a).toNat).length ≤ (q - u.r p).toNat → u.mem q = s.mem q) ∧ Keeps L s u := by
  intro k
  induction k with
  | zero =>
    intro s l hp ht hn hl H
    have hn : (s.r a).toNat < 10 := by simpa using hn
    have q0 : s.r a / 10 = 0 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_udiv]; exact Nat.div_eq_of_lt hn
    have B := body s hp ht
    rw [ite_eq_left q0] at B
    obtain ⟨u, g, pu, u1, u2, u3, u4⟩ := B
    unfold digits
    rw [ite_eq_left hn]
    rw [Nat.mod_eq_of_lt hn] at u3
    refine ⟨u, g, pu, by rw [u2]; rfl, by rw [u2, u3]; exact H.cons (by omega), fun q hq => ?_, u4⟩
    simp only [List.length_cons, List.length_nil] at hq
    rw [u3, st1, ite_eq_right (by bv_omega)]
  | succ k ih =>
    intro s l hp ht hn hl H
    have B := body s hp ht
    have dv : (s.r a / 10).toNat = (s.r a).toNat / 10 := BitVec.toNat_udiv
    by_cases hs : (s.r a).toNat < 10
    · have q0 : s.r a / 10 = 0 := by apply BitVec.eq_of_toNat_eq; rw [dv]; exact Nat.div_eq_of_lt hs
      rw [ite_eq_left q0] at B
      obtain ⟨u, g, pu, u1, u2, u3, u4⟩ := B
      unfold digits
      rw [ite_eq_left hs]
      rw [Nat.mod_eq_of_lt hs] at u3
      refine ⟨u, g, pu, by rw [u2]; rfl, by rw [u2, u3]; exact H.cons (by omega), fun q hq => ?_, u4⟩
      simp only [List.length_cons, List.length_nil] at hq
      rw [u3, st1, ite_eq_right (by bv_omega)]
    · have q0 : ¬ s.r a / 10 = 0 := fun h => by rw [h] at dv; simp at dv; omega
      rw [ite_eq_right q0] at B
      obtain ⟨u, g, pu, u1, u2, u3, u4⟩ := B
      have hn' : (u.r a).toNat < 10 ^ (k + 1) := by rw [u1, dv]; rw [Nat.pow_succ] at hn; omega
      obtain ⟨w, g', pw, w1, w2, w3, w4⟩ := ih u (BitVec.ofNat 8 (48 + (s.r a).toNat % 10) :: l) pu ((u4 t tl).trans ht) hn' (by simp only [List.length_cons]; omega) (by rw [u2, u3]; exact H.cons (by omega))
      have len := digits_length k _ hn'
      rw [u1, dv] at w1 w2 w3 len
      have e : digits (s.r a).toNat = digits ((s.r a).toNat / 10) ++ [BitVec.ofNat 8 (48 + (s.r a).toNat % 10)] := by rw [digits, ite_eq_right hs]
      rw [e]
      generalize digits ((s.r a).toNat / 10) = d at *
      refine ⟨w, g.trans g', pw, ?_, ?_, fun q hq => ?_, u4.trans w4⟩
      · rw [w1, u2]; simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
      · rw [List.append_assoc]; exact w2
      · simp only [List.length_append, List.length_cons, List.length_nil] at hq
        rw [w3 q (by omega), u3, st1, ite_eq_right]
        rw [w1, u2] at hq
        bv_omega

theorem under_one {q s : W} {n : Nat} (hq : 32 ≤ (q - (s - 32)).toNat) (ln : n ≤ 20) : ¬ q = s - 1 - BitVec.ofNat 64 n - 1 := by bv_omega
theorem under_all {q s : W} {n : Nat} (hq : 32 ≤ (q - (s - 32)).toNat) (ln : n ≤ 20) : n ≤ (q - (s - 1 - BitVec.ofNat 64 n)).toNat := by bv_omega
theorem back_one (s : W) (n : Nat) : s - 1 - BitVec.ofNat 64 n = s - BitVec.ofNat 64 (n + 1) := by bv_omega
theorem back_two (s : W) (n : Nat) : s - 1 - BitVec.ofNat 64 n - 1 = s - BitVec.ofNat 64 (n + 1 + 1) := by bv_omega
theorem under_end {q s : W} (hq : 32 ≤ (q - (s - 32)).toNat) : ¬ q = s - 1 := by bv_omega

/-- The kernel is asked (call number no, in register nr) to write these bytes to the standard output. -/
structure Asks (u : State) (nr fd adr len : Nat) (no : W) (text : List (BitVec 8)) : Prop where
  call : u.r nr = no
  file : u.r fd = 1
  many : (u.r len).toNat = text.length
  bytes : Holds u.mem (u.r adr) text

/-- From the three parts of a piece: before the loop, one turn of it, after it. -/
theorem number_written {c : Code} {s : State} {head out call a p t g sp nr fd adr len : Nat} {no x : W} {neg : Bool} {L M : List Nat}
    (tl : t ∉ L) (gl : g ∉ L) (sl : sp ∉ L) (LM : ∀ q ∈ L, q ∈ M)
    (pre : Reach c s head fun u => u.r a = x ∧ u.r p = s.r sp - 1 ∧ u.r t = 10 ∧ u.r g = (if neg then 1 else 0) ∧ u.r sp = s.r sp - 32 ∧ u.mem = st1 s.mem (s.r sp - 1) 10 ∧ Keeps M s u)
    (body : ∀ s : State, s.pc = head → s.r t = 10 → Reach c s (if s.r a / 10 = 0 then out else head) fun u =>
      u.r a = s.r a / 10 ∧ u.r p = s.r p - 1 ∧ u.mem = st1 s.mem (s.r p - 1) (BitVec.ofNat 8 (48 + (s.r a).toNat % 10)) ∧ Keeps L s u)
    (post : ∀ u : State, u.pc = out → u.r g = (if neg then 1 else 0) → Reach c u call fun w => w.r nr = no ∧ w.r fd = 1 ∧ w.r adr = (if neg then u.r p - 1 else u.r p) ∧
      w.r len = u.r sp + 32 - (if neg then u.r p - 1 else u.r p) ∧ w.r sp = u.r sp ∧ w.mem = (if neg then st1 u.mem (u.r p - 1) 45 else u.mem) ∧ Keeps M u w) :
    Reach c s call fun w => Asks w nr fd adr len no ((if neg then [45] else []) ++ digits x.toNat ++ [10]) ∧ w.r sp = s.r sp - 32 ∧
      (∀ q : W, 32 ≤ (q - (s.r sp - 32)).toNat → w.mem q = s.mem q) ∧ Keeps M s w ∧
      w.r adr = s.r sp - BitVec.ofNat 64 ((if neg then [45] else []) ++ digits x.toNat ++ [10]).length ∧ ((if neg then [45] else []) ++ digits x.toNat ++ [10]).length ≤ 22 := by
  obtain ⟨u, g1, pu, u1, u2, u3, u4, u5, u6, u7⟩ := pre
  have hx : x.toNat < 10 ^ (19 + 1) := Nat.lt_trans x.isLt (by decide)
  have T : Holds u.mem (u.r p) [10] := by
    rw [u2, u6]; intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    simp [st1]
  obtain ⟨v, g2, pv, v1, v2, v3, v4⟩ := digits_loop tl body 19 u [10] pu u3 (by rw [u1]; exact hx) (by simp) T
  have ln := digits_length 19 _ hx
  rw [u1] at v1 v2 v3
  obtain ⟨w, g3, pw, w1, w2, w3, w4, w5, w6, w7⟩ := post v pv ((v4 g gl).trans u4)
  rw [v4 sp sl, u5] at w4 w5
  generalize digits x.toNat = d at *
  have K : Keeps M s w := (u7.trans (v4.mono LM)).trans w7
  have dl : 0 < 2 ^ 64 := by decide
  cases neg
  · simp only [Bool.false_eq_true, ite_false] at w3 w4 w6 ⊢
    refine ⟨w, (g1.trans g2).trans g3, pw, ⟨w1, w2, ?_, by rw [w3, w6]; exact v2⟩, w5, fun q hq => ?_, K, ?_, ?_⟩
    · rw [w4, v1, u2]; simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]; bv_omega
    · rw [w6, v3 q (by rw [v1, u2]; bv_omega), u6, st1, ite_eq_right (by bv_omega)]
    · rw [w3, v1, u2]; simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]; exact back_one _ _
    · simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil]; omega
  · simp only [ite_true] at w3 w4 w6 ⊢
    rw [show [(45 : BitVec 8)] ++ d ++ [10] = 45 :: (d ++ [10]) from rfl]
    have v5 := v2.cons (x := 45) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    refine ⟨w, (g1.trans g2).trans g3, pw, ⟨w1, w2, ?_, by rw [w3, w6]; exact v5⟩, w5, fun q hq => ?_, K, ?_, ?_⟩
    · rw [w4, v1, u2]; simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
    · have pe : v.r p = s.r sp - 1 - BitVec.ofNat 64 d.length := by rw [v1, u2]
      have n1 : ¬ q = v.r p - 1 := by rw [pe]; exact under_one hq ln
      have n2 : d.length ≤ (q - v.r p).toNat := by rw [pe]; exact under_all hq ln
      have n3 : ¬ q = s.r sp - 1 := under_end hq
      rw [w6]; simp only [st1]; rw [ite_eq_right n1, v3 q n2, u6]; simp only [st1]; rw [ite_eq_right n3]
    · rw [w3, v1, u2]; simp only [List.length_append, List.length_cons, List.length_nil]; exact back_two _ _
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-! ### Division, as the machines have it -/

/-- `div` of x86-64: the 128 bits of rdx and rax by d; it stops the program if the answer has no room. -/
def quot (hi lo d : W) : W := BitVec.ofNat 64 ((hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat)
def over (hi lo d : W) : W := BitVec.ofNat 64 ((hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat)
def State.div (s : State) (n d : Nat) : State :=
  if (s.r 2).ult (s.r d) then { s with pc := s.pc + n, fl := none, r := put (put s.r 0 (quot (s.r 2) (s.r 0) (s.r d))) 2 (over (s.r 2) (s.r 0) (s.r d)) } else s.halt
theorem quot_ten (x : W) : quot 0 x 10 = x / 10 := by
  apply BitVec.eq_of_toNat_eq; rw [quot, BitVec.toNat_udiv, BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl, show (10 : W).toNat = 10 from rfl]; omega
theorem rem_ten (x : W) : over 0 x 10 = x % 10 := by
  apply BitVec.eq_of_toNat_eq; rw [over, BitVec.toNat_umod, BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl, show (10 : W).toNat = 10 from rfl]; omega
theorem lt_ten : (0 : W).ult 10 = true := by decide
/-- The lowest byte of a register is replaced. -/
def lowByte (x : W) (y : BitVec 8) : W := (x &&& ~~~0xff) ||| y.setWidth 64
theorem lowByte_byte (x : W) (y : BitVec 8) : (lowByte x y).setWidth 8 = y := by
  unfold lowByte; ext i hi
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp
/-- RISC-V: what is divided by 0 gives all ones. -/
def divu (x y : W) : W := if y = 0 then -1 else x / y
theorem divu_ten (x : W) : divu x 10 = x / 10 := by unfold divu; rw [ite_eq_right (by decide)]
theorem digit_low (x : W) : (x % 10).setWidth 8 + 48 = BitVec.ofNat 8 (48 + x.toNat % 10) := by
  apply BitVec.eq_of_toNat_eq; simp; omega
theorem digit_wide (x : W) : (x % 10 + 48).setWidth 8 = BitVec.ofNat 8 (48 + x.toNat % 10) := by
  apply BitVec.eq_of_toNat_eq; simp; omega
theorem sub_ten (x : W) : x - x / 10 * 10 = x % 10 := by
  have h1 : (x / 10).toNat = x.toNat / 10 := BitVec.toNat_udiv
  have h2 : (x % 10).toNat = x.toNat % 10 := BitVec.toNat_umod
  generalize x / 10 = q at *; generalize x % 10 = r at *
  bv_omega
theorem line_unsigned (x : W) : line (x.toNat : Int) = (if false then [45] else []) ++ digits x.toNat ++ [10] := by
  unfold line; rw [ite_eq_right (by omega)]; rfl
theorem line_signed (x : W) : line x.toInt = (if x.slt 0 then [45] else []) ++ digits (if x.slt 0 then 0 - x else x).toNat ++ [10] := by
  have e := BitVec.toInt_eq_toNat_cond x
  have h := x.isLt
  unfold line
  by_cases n : x.toInt < 0
  · have s : x.slt 0 = true := by simp only [BitVec.slt, decide_eq_true_eq]; exact n
    have a : x.toInt.natAbs = (0 - x).toNat := by split at e <;> bv_omega
    rw [ite_eq_left n, s, a]; rfl
  · have s : x.slt 0 = false := by simp only [BitVec.slt, decide_eq_false_iff_not]; exact n
    have a : x.toInt.natAbs = x.toNat := by split at e <;> omega
    rw [ite_eq_right n, s, a]; rfl

theorem put_at (r : Nat → W) (n : Nat) (x : W) : put r n x n = x := by simp [put]
theorem low_zero : wide (low 0) = 0 := by decide
theorem low_one : wide (low 1) = 1 := by decide
theorem one_zero : ¬ (1 : W) = 0 := by decide
theorem one_byte (m : Bytes) (a : W) (x : BitVec 8) : Holds (st1 m a x) a [x] := by
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  obtain rfl : i = 0 := by omega
  simp [st1]

end Ki.Vec
