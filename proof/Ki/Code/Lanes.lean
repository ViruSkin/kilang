import Ki.Code.Vec
/-! What is so of lanes, for the proofs about the loops of `dot`. Nothing here is to be trusted. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ki.Vec

theorem getLsbD_mk (w : Nat) (hw : 0 < w) (f : Nat → BitVec w) : ∀ n j, (mk w n f).getLsbD j = (decide (j < n * w) && decide (j < 256) && (f (j / w)).getLsbD (j % w))
  | 0, j => by simp [mk]
  | n + 1, j => by
    simp only [mk, BitVec.getLsbD_or, getLsbD_mk w hw f n, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have e : (n + 1) * w = n * w + w := Nat.succ_mul n w
    by_cases h : j < n * w
    · have : j < (n + 1) * w := by omega
      simp [h, this]
    · by_cases h2 : j < (n + 1) * w
      · have hd : j / w = n := by rw [Nat.div_eq_iff hw]; constructor <;> omega
        have hm : j % w = j - n * w := by have := Nat.div_add_mod j w; rw [hd, Nat.mul_comm] at this; omega
        have h3 : j - n * w < 256 ∨ 256 ≤ j := by omega
        by_cases h4 : j < 256
        · have h5 : j - n * w < 256 := by omega
          simp [h, h2, hd, hm, h4, h5]
        · simp [h, h2, h4]
      · have hlt : ¬ j - n * w < w := by omega
        simp [h, h2, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hlt)]

theorem lane_mk {w n i : Nat} (hw : 0 < w) (f : Nat → BitVec w) (hi : i < n) (h : n * w ≤ 256) : lane w (mk w n f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e : (i + 1) * w ≤ n * w := Nat.mul_le_mul_right w hi
  rw [Nat.succ_mul] at e
  have hd : (i * w + j) / w = i := by rw [Nat.div_eq_iff hw]; constructor <;> omega
  have hm : (i * w + j) % w = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have h1 : i * w + j < n * w := by omega
  have h2 : i * w + j < 256 := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', getLsbD_mk w hw, hd, hm, h1, h2, hj, decide_true, Bool.true_and]

/-- Two lanes of 8 bits as one of 16. -/
theorem lane_16_8 {n i : Nat} (f : Nat → BitVec 8) (hi : 2 * i + 1 < n) (h : n * 8 ≤ 256) : lane 16 (mk 8 n f) i = f (2 * i + 1) ++ f (2 * i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : i * 16 + j < n * 8 := by omega
  have h2 : i * 16 + j < 256 := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', getLsbD_mk 8 (by decide), hj, h1, h2, decide_true, Bool.true_and, BitVec.getLsbD_append]
  by_cases h3 : j < 8
  · have e1 : (i * 16 + j) / 8 = 2 * i := by omega
    have e2 : (i * 16 + j) % 8 = j := by omega
    simp [h3, e1, e2]
  · have e1 : (i * 16 + j) / 8 = 2 * i + 1 := by omega
    have e2 : (i * 16 + j) % 8 = j - 8 := by omega
    simp [h3, e1, e2]

/-- What `punpcklbw` with itself and `psraw` by 8 make of a byte: the same number in 16 bits. -/
theorem spread (b : BitVec 8) : (b ++ b).sshiftRight 8 = b.signExtend 16 := by revert b; decide

theorem sext_sext (b : BitVec 8) : (b.signExtend 16).signExtend 32 = b.signExtend 32 := by revert b; decide

theorem lane_sse {w i : Nat} (s : State) (n d : Nat) (x : BitVec 256) (h : i * w + w ≤ 128) : lane w ((s.sse n d x).v d) i = lane w x i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : i * w + j < 128 := by omega
  have h2 : i * w + j < 256 := by omega
  simp [lane, State.sse, State.vec, put, BitVec.getLsbD_extractLsb', hj, h1, h2, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]

theorem lane_half {w i : Nat} (x : BitVec 256) (h : i * w + w ≤ 128) : lane w (half x) i = lane w x i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : i * w + j < 128 := by omega
  have h2 : i * w + j < 256 := by omega
  simp [lane, half, BitVec.getLsbD_extractLsb', hj, h1, h2]

theorem lane_zero (w i : Nat) : lane w 0 i = 0 := by simp [lane]

theorem lane_over {w i : Nat} (x y : BitVec 256) (h : i * w + w ≤ 128) : lane w ((x.setWidth 128).setWidth 256 ||| (y >>> 128) <<< 128) i = lane w x i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : i * w + j < 128 := by omega
  have h2 : i * w + j < 256 := by omega
  simp [lane, BitVec.getLsbD_extractLsb', hj, h1, h2, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]

theorem lane_twice (x : BitVec 256) {k : Nat} (h : k < 8) : lane 16 (mk 8 16 fun i => lane 8 x (i / 2)) k = lane 8 x k ++ lane 8 x k := by
  rw [lane_16_8 _ (by omega) (by omega)]
  congr 2 <;> omega
theorem lane_twice' (x : BitVec 256) {k : Nat} (h : k < 8) : lane 16 (mk 8 16 fun i => lane 8 x (8 + i / 2)) k = lane 8 x (8 + k) ++ lane 8 x (8 + k) := by
  rw [lane_16_8 _ (by omega) (by omega)]
  congr 2 <;> omega

/-- A mask of all bits from k on cuts off what is left by 2^k. -/
theorem mask (x c : W) (k : Nat) (hc : ∀ i < 64, c.getLsbD i = decide (k ≤ i)) : x &&& c = BitVec.ofNat 64 (x.toNat / 2 ^ k * 2 ^ k) := by
  have h : x &&& c = (x >>> k) <<< k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, hc i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases h : k ≤ i
    · have : ¬ i < k := by omega
      simp [h, this, Nat.add_sub_cancel' h]
    · have : i < k := by omega
      simp [h, this]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-! Steps, one after another. -/

/-- The machine comes from s to t. -/
def Go (c : Code) (s t : State) : Prop := ∃ n, run c n s = t

theorem Go.refl {c : Code} (s : State) : Go c s s := ⟨0, rfl⟩
theorem Go.step {c : Code} {s t : State} {f : Step} (h : c.at s.pc = some f) (g : Go c (f s) t) : Go c s t := by
  obtain ⟨n, g⟩ := g
  exact ⟨n + 1, by simp only [run, h]; exact g⟩
theorem Go.at {c : Code} {s t : State} {f : Step} (p : Nat) (hp : s.pc = p) (h : c.at p = some f) (g : Go c (f s) t) : Go c s t := Go.step (by rw [hp]; exact h) g
theorem run_add (c : Code) : ∀ (n k : Nat) (s : State), run c (n + k) s = run c k (run c n s)
  | 0, k, s => by simp [run]
  | n + 1, k, s => by
    rw [Nat.succ_add]
    simp only [run]
    split
    · exact run_add c n k _
    · rename_i h
      cases k with
      | zero => rfl
      | succ k => simp only [run, h]
theorem Go.trans {c : Code} {s t u : State} (g : Go c s t) (h : Go c t u) : Go c s u := by
  obtain ⟨n, rfl⟩ := g
  obtain ⟨k, rfl⟩ := h
  exact ⟨n + k, run_add c n k s⟩

/-- The sum of the first n lanes of 32 bits. -/
def hsum (x : BitVec 256) : Nat → BitVec 32
  | 0 => 0
  | n + 1 => hsum x n + lane 32 x n

theorem lane_sse' {w i : Nat} (s : State) (n d : Nat) (x : BitVec 256) (h : i * w + w ≤ 128) : lane w ((s.sse n d x).v d) i = lane w x i := lane_sse s n d x h
theorem sse_v (s : State) (n d : Nat) (x : BitVec 256) {q : Nat} (h : q ≠ d) : (s.sse n d x).v q = s.v q := by simp [State.sse, State.vec, put, h]
theorem sse_r (s : State) (n d : Nat) (x : BitVec 256) : (s.sse n d x).r = s.r := rfl
theorem sse_mem (s : State) (n d : Nat) (x : BitVec 256) : (s.sse n d x).mem = s.mem := rfl
theorem set_v (s : State) (n d : Nat) (x : W) : (s.set n d x).v = s.v := rfl
theorem set_r (s : State) (n d : Nat) (x : W) {q : Nat} (h : q ≠ d) : (s.set n d x).r q = s.r q := by simp [State.set, put, h]
theorem set_mem (s : State) (n d : Nat) (x : W) : (s.set n d x).mem = s.mem := rfl
theorem low_wide (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by simp
theorem put_same {α} (f : Nat → α) (d : Nat) (x : α) : put f d x d = x := by simp [put]
theorem put_other {α} (f : Nat → α) (d : Nat) (x : α) {q : Nat} (h : q ≠ d) : put f d x q = f q := by simp [put, h]

/-- f from i on, n of them, one after another. -/
def part (f : Nat → BitVec 32) (i : Nat) : Nat → BitVec 32
  | 0 => 0
  | n + 1 => part f i n + f (i + n)
theorem dot8_add (m a b i) : ∀ n, dot8 m a b (i + n) = dot8 m a b i + part (term m a b) i n
  | 0 => by simp [part]
  | n + 1 => by rw [← Nat.add_assoc, dot8, dot8_add m a b i n, part, BitVec.add_assoc]

theorem dot8_congr {m m' : W → BitVec 8} {a b : W} : ∀ n, (∀ j < n, m' (a + BitVec.ofNat 64 j) = m (a + BitVec.ofNat 64 j) ∧ m' (b + BitVec.ofNat 64 j) = m (b + BitVec.ofNat 64 j)) → dot8 m' a b n = dot8 m a b n
  | 0, _ => rfl
  | n + 1, h => by rw [dot8, dot8, dot8_congr n fun j hj => h j (by omega), term, term, (h n (by omega)).1, (h n (by omega)).2]


/-- The product of two numbers of 8 bits has room in 16. -/
theorem mul_8 (x y : BitVec 8) : (x.signExtend 16 * y.signExtend 16).signExtend 32 = x.signExtend 32 * y.signExtend 32 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_mul, BitVec.toInt_mul]
  simp only [BitVec.toInt_signExtend_of_le (show 8 ≤ 16 by decide), BitVec.toInt_signExtend_of_le (show 8 ≤ 32 by decide)]
  have h1 := x.toInt_lt; have h2 := x.le_toInt; have h3 := y.toInt_lt; have h4 := y.le_toInt
  have h : (x.toInt * y.toInt).natAbs ≤ 128 * 128 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

/-- From s to t the memory stays as it was, and all registers but those of L. -/
structure Same (L : List Nat) (s t : State) : Prop where
  mem : t.mem = s.mem
  r : ∀ q, q ∉ L → t.r q = s.r q
theorem Same.trans {L : List Nat} {s t u : State} (h : Same L s t) (g : Same L t u) : Same L s u := ⟨g.mem.trans h.mem, fun q hq => (g.r q hq).trans (h.r q hq)⟩
theorem Same.refl (L : List Nat) (s : State) : Same L s s := ⟨rfl, fun _ _ => rfl⟩

theorem low_sext {n : Nat} (h : n ≤ 32) (x : BitVec n) : (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, this, decide_true, Bool.true_and]
theorem low_mul (x y : BitVec 64) : (x * y).setWidth 32 = x.setWidth 32 * y.setWidth 32 := by simp [BitVec.setWidth_mul]

/-- A loop: what holds before the first round and is carried from each to the next holds after all of them. -/
theorem loop {c : Code} (I : Nat → State → Prop) (N : Nat) (h : ∀ i s, i < N → I i s → ∃ t, Go c s t ∧ I (i + 1) t) : ∀ i, i ≤ N → ∀ s, I 0 s → ∃ t, Go c s t ∧ I i t
  | 0, _, s, h0 => ⟨s, .refl s, h0⟩
  | i + 1, hi, s, h0 =>
    let ⟨t, g, ht⟩ := loop I N h i (by omega) s h0
    let ⟨u, g', hu⟩ := h i t (by omega) ht
    ⟨u, g.trans g', hu⟩

/-! Memory. -/

theorem ld_congr {m m' : W → BitVec 8} {a : W} : ∀ {n}, (∀ i < n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) → ld m' a n = ld m a n
  | 0, _ => rfl
  | n + 1, h => by simp only [ld]; rw [h n (by omega), ld_congr fun i hi => h i (by omega)]

theorem ld_bit (m : W → BitVec 8) (a : W) : ∀ (n i : Nat), i < 8 * n → (ld m a n).getLsbD i = (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)
  | 0, i, h => by omega
  | n + 1, i, h => by
    simp only [ld, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hi : i < 8 * n
    · rw [ite_eq_left hi, ld_bit m a n i hi]
    · have h1 : i / 8 = n := by omega
      have h2 : i - 8 * n = i % 8 := by omega
      rw [ite_eq_right hi, h1, h2]

theorem at_off (a : W) {i : Nat} (h : i < 2 ^ 64) : (a + BitVec.ofNat 64 i - a).toNat = i := by bv_omega

theorem ld_st4_same (m : W → BitVec 8) (a : W) (x : BitVec 32) : ld (st4 m a x) a 4 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ld_bit _ _ _ _ (by omega)]
  have h : 8 * (i / 8) + i % 8 = i := by omega
  simp only [st4, at_off a (show i / 8 < 2 ^ 64 by omega), show i / 8 < 4 by omega, ite_true, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h, show i % 8 < 8 by omega, decide_true, Bool.true_and]
theorem ld_st4_other (m : W → BitVec 8) (a b : W) (x : BitVec 32) (h1 : 4 ≤ (b - a).toNat) (h2 : (b - a).toNat ≤ 2 ^ 64 - 4) : ld (st4 m a x) b 4 = ld m b 4 := by
  apply ld_congr
  intro i hi
  have : ¬ (b + BitVec.ofNat 64 i - a).toNat < 4 := by bv_omega
  simp only [st4, this, ite_false]
theorem ld_st8_same (m : W → BitVec 8) (a b : W) (x : W) (k : Nat) (hb : b = a + BitVec.ofNat 64 (4 * k)) (hk : k < 2) : ld (st8 m a x) b 4 = x.extractLsb' (k * 32) 32 := by
  subst hb
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ld_bit _ _ _ _ (by omega)]
  have e : (a + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (i / 8) - a).toNat = 4 * k + i / 8 := by bv_omega
  have h : 8 * (4 * k + i / 8) + i % 8 = k * 32 + i := by omega
  simp only [st8, e, show 4 * k + i / 8 < 8 by omega, ite_true, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h, show i % 8 < 8 by omega, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb', hi]
theorem ld_st8_other (m : W → BitVec 8) (a b : W) (x : W) (h1 : 8 ≤ (b - a).toNat) (h2 : (b - a).toNat ≤ 2 ^ 64 - 4) : ld (st8 m a x) b 4 = ld m b 4 := by
  apply ld_congr
  intro i hi
  have : ¬ (b + BitVec.ofNat 64 i - a).toNat < 8 := by bv_omega
  simp only [st8, this, ite_false]
theorem half_lane (x : BitVec 256) (j k : Nat) (hk : k < 2) : (lane 64 x j).extractLsb' (k * 32) 32 = lane 32 x (2 * j + k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : k * 32 + i < 64 := by omega
  have h2 : j * 64 + (k * 32 + i) = (2 * j + k) * 32 + i := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', hi, h1, h2, decide_true, Bool.true_and]

/-- Out of the 16 bytes from p on the memory is as it was. -/
def Out (p : W) (m m' : W → BitVec 8) : Prop := ∀ x, 16 ≤ (x - p).toNat → m' x = m x
theorem Out.trans {p : W} {m m' m'' : W → BitVec 8} (h : Out p m m') (g : Out p m' m'') : Out p m m'' := fun x hx => (g x hx).trans (h x hx)
theorem Out.refl (p : W) (m : W → BitVec 8) : Out p m m := fun _ _ => rfl
theorem Out.st4 (p : W) (m : W → BitVec 8) (a : W) (x : BitVec 32) (h : (a - p).toNat ≤ 12) : Out p m (st4 m a x) := by
  intro q hq
  have : ¬ (q - a).toNat < 4 := by bv_omega
  simp only [Vec.st4, this, ite_false]
theorem Out.st8 (p : W) (m : W → BitVec 8) (a : W) (x : W) (h : (a - p).toNat ≤ 8) : Out p m (st8 m a x) := by
  intro q hq
  have : ¬ (q - a).toNat < 8 := by bv_omega
  simp only [Vec.st8, this, ite_false]
theorem Out.elem {p : W} {m m' : W → BitVec 8} (h : Out p m m') {a : W} {n j : Nat} (ha : ∀ i < 4 * n, 16 ≤ (a + BitVec.ofNat 64 i - p).toNat) (hj : j < n) : elem32 m' a j = elem32 m a j := by
  apply ld_congr
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (ha _ (by omega))

theorem low_wide' (x : BitVec 32) : low (wide x) = x := low_wide x
theorem keep_v (s : State) (n d : Nat) (x : W) : (s.keep n d x).v = s.v := rfl
theorem keep_same (s : State) (n d : Nat) (x : W) : (s.keep n d x).r d = x := by simp [State.keep, put]
theorem set_same (s : State) (n d : Nat) (x : W) : (s.set n d x).r d = x := by simp [State.set, put]
theorem keep_r (s : State) (n d : Nat) (x : W) {q : Nat} (h : q ≠ d) : (s.keep n d x).r q = s.r q := by simp [State.keep, put, h]
theorem keep_mem (s : State) (n d : Nat) (x : W) : (s.keep n d x).mem = s.mem := rfl
theorem vec_v (s : State) (n d : Nat) (x : BitVec 256) {q : Nat} (h : q ≠ d) : (s.vec n d x).v q = s.v q := by simp [State.vec, put, h]
theorem vec_same (s : State) (n d : Nat) (x : BitVec 256) : (s.vec n d x).v d = x := by simp [State.vec, put]
theorem vec_r (s : State) (n d : Nat) (x : BitVec 256) : (s.vec n d x).r = s.r := rfl
theorem vec_mem (s : State) (n d : Nat) (x : BitVec 256) : (s.vec n d x).mem = s.mem := rfl
theorem store4_r (s : State) (n : Nat) (a : W) (x : BitVec 32) : (s.store4 n a x).r = s.r := rfl
theorem store4_v (s : State) (n : Nat) (a : W) (x : BitVec 32) : (s.store4 n a x).v = s.v := rfl
theorem store4_mem (s : State) (n : Nat) (a : W) (x : BitVec 32) : (s.store4 n a x).mem = st4 s.mem a x := rfl
theorem store8_r (s : State) (n : Nat) (a : W) (x : W) : (s.store8 n a x).r = s.r := rfl
theorem store8_v (s : State) (n : Nat) (a : W) (x : W) : (s.store8 n a x).v = s.v := rfl
theorem store8_mem (s : State) (n : Nat) (a : W) (x : W) : (s.store8 n a x).mem = st8 s.mem a x := rfl
theorem low8 (x : W) (b : Bool) : (((x >>> 8) <<< 8 ||| if b then 1 else 0).setWidth 8).setWidth 64 = if b then (1 : W) else 0 := by
  have h : ∀ y : W, (((x >>> 8) <<< 8 ||| y).setWidth 8 : BitVec 8) = y.setWidth 8 := fun y => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, BitVec.getLsbD_shiftLeft]
  rw [h]; cases b <;> rfl

theorem cmp_r (s : State) (n : Nat) (a b : W) : (s.cmp n a b).r = s.r := rfl
theorem jump_r (s : State) (n t : Nat) (c : W → W → Bool) : (s.jump n t c).r = s.r := by unfold State.jump; split <;> rfl

theorem low8_1 (x : W) : (((x >>> 8) <<< 8 ||| 1).setWidth 8).setWidth 64 = (1 : W) := low8 x true
theorem low8_0 (x : W) : (((x >>> 8) <<< 8 ||| 0).setWidth 8).setWidth 64 = (0 : W) := low8 x false

end Ki.Vec
