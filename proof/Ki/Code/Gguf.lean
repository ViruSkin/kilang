import Ki.Code.Blocks
/-! What the loops of `dot` over the blocks of a GGUF file need, whatever the machine. -/
set_option linter.unusedSimpArgs false
namespace Ki.Vec

theorem gval_congr (E : Env) (cvt mulr) (t : Nat) {m m' : W → BitVec 8} {a b sb : W} (h : ∀ i < (gsize t).toNat, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h1 : ∀ i < 32, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h2 : ∀ i < 4, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    gval E cvt mulr t m' a b sb = gval E cvt mulr t m a b sb := by
  have g : 18 ≤ (gsize t).toNat := by unfold gsize; split <;> decide
  have ea : ∀ (c n : Nat), c + n ≤ (gsize t).toNat → ∀ i < n, m' (a + BitVec.ofNat 64 c + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := fun c n hc i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)
  have d : ld m' a 2 = ld m a 2 := ld_congr fun i hi => h i (by omega)
  have q : ld m' sb 4 = ld m sb 4 := ld_congr h2
  have w4' : ∀ z c, c + 16 ≤ (gsize t).toNat → bsum (w4 z) m' (a + BitVec.ofNat 64 c) b = bsum (w4 z) m (a + BitVec.ofNat 64 c) b := fun z c hc =>
    bsum_congr (fun i hi => by simp only [w4]; split <;> rw [ea c 16 hc _ (by omega)]) h1
  unfold gval
  split
  · rw [d, q, show bsum (w4 8) m' (a + 2) b = bsum (w4 8) m (a + 2) b from w4' 8 2 (by decide)]
  · have e : ld m' (a + 2) 2 = ld m (a + 2) 2 := ld_congr fun i hi => ea 2 2 (by decide) i hi
    rw [d, q, e, show bsum (w4 0) m' (a + 4) b = bsum (w4 0) m (a + 4) b from w4' 0 4 (by decide), isum_congr (f := w8 m' b) (g := w8 m b) fun i hi => by rw [w8, w8, h1 i hi]]
  · rename_i n2 n3
    have g' : (gsize t).toNat = 34 := by unfold gsize; split <;> first | contradiction | rfl
    rw [d, q, bsum_congr (w := w8) (p := a + 2) (fun i hi => by rw [w8, w8]; exact congrArg _ (ea 2 32 (by omega) i hi)) h1]

theorem lane_16_ld (m : W → BitVec 8) (a : W) (k : Nat) (hk : k < 2) : lane 16 (mk 32 1 fun _ => ld m a 4) k = ld m (a + BitVec.ofNat 64 (2 * k)) 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : k * 16 + i < 1 * 32 := by omega
  have h0 : k * 16 + i < 256 := by omega
  have h2 : (k * 16 + i) % 32 = k * 16 + i := by omega
  have h3 : (k * 16 + i) / 8 = 2 * k + i / 8 := by omega
  have h4 : (k * 16 + i) % 8 = i % 8 := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_mk 32 (by decide) _ 1, h2, ld_bit _ _ 4 _ (by omega), ld_bit _ _ 2 _ hi, h3, h4]
  simp only [h1, h0, decide_true, Bool.true_and, BitVec.ofNat_add, BitVec.add_assoc]

theorem u13 (h : BitVec 16) : ((h.setWidth 64).setWidth 32 &&& 0x7fff#32 : BitVec 32) = (h &&& 0x7fff#16).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have : (0x7fff#32).toNat = 2 ^ 15 - 1 := rfl
  have e : (0x7fff#16).toNat = 2 ^ 15 - 1 := rfl
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, this, e, Nat.and_two_pow_sub_one_eq_mod]
  omega
theorem u13x (h : BitVec 16) : (low (h.setWidth 64) &&& 0x7fff : BitVec 32) = (h &&& 0x7fff#16).setWidth 32 := u13 h
theorem wide_ult (x y : BitVec 32) : (wide x).ult (wide y) = x.ult y := by
  simp only [wide, BitVec.ult, BitVec.toNat_setWidth]
  congr 1
  have := x.isLt; have := y.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
theorem w16 (h : BitVec 16) : (h.setWidth 64).setWidth 16 = h := by simp

theorem xor128 : ∀ x : BitVec 8, BitVec.ofNat 32 (x ^^^ 0x80#8).toNat = x.signExtend 32 + 128#32 := by decide +kernel
theorem lane_32_64 (f : Nat → BitVec 64) (i k : Nat) (hi : i < 4) (hk : k < 2) : lane 32 (mk 64 4 f) (2 * i + k) = (f i).extractLsb' (32 * k) 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : (2 * i + k) * 32 + j < 4 * 64 := by omega
  have h0 : (2 * i + k) * 32 + j < 256 := by omega
  have h2 : ((2 * i + k) * 32 + j) / 64 = i := by omega
  have h3 : ((2 * i + k) * 32 + j) % 64 = 32 * k + j := by omega
  simp only [lane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [getLsbD_mk 64 (by decide) _ 4, h2, h3]
  simp only [h1, h0, decide_true, Bool.true_and]
theorem ofNat_low (n : Nat) : (BitVec.ofNat 64 n).extractLsb' (32 * 0) 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mul_zero, Nat.shiftRight_zero]
  omega
/-- The sum of 8 bytes, each with 128 added to it. -/
theorem psad_low (x : BitVec 256) (f : Nat → BitVec 8) (i : Nat) (hi : i < 2) (h : ∀ j < 16, lane 8 x j = f j ^^^ 0x80#8) :
    lane 32 (psad x 0) (2 * i) = isum (fun j => (f (8 * i + j)).signExtend 32 + 128#32) 8 := by
  rw [psad, show 2 * i = 2 * i + 0 from rfl, lane_32_64 _ i 0 (by omega) (by omega), ofNat_low]
  simp only [nsum, isum, BitVec.ofNat_add, lane_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero, Nat.zero_sub, Nat.add_zero, show (0 : BitVec 8).toNat = 0 from rfl]
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  simp only [xor128]
  rfl

/-- Four small numbers added in 16 bits and then made 32 bits. -/
theorem four16 (a b c d : BitVec 8) : (a.signExtend 16 + b.signExtend 16 + (c.signExtend 16 + d.signExtend 16)).signExtend 32 = a.signExtend 32 + b.signExtend 32 + (c.signExtend 32 + d.signExtend 32) := by
  have e : ∀ x : BitVec 8, x.signExtend 16 = BitVec.ofInt 16 x.toInt := by decide +kernel
  have r : ∀ x : BitVec 8, -128 ≤ x.toInt ∧ x.toInt ≤ 127 := by decide +kernel
  have ha := r a; have hb := r b; have hc := r c; have hd := r d
  rw [e, e, e, e, ← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_add, sext_ofInt _ (by omega) (by omega), sext_int, sext_int, sext_int, sext_int, BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_add]

theorem nib_l0 : ∀ b : BitVec 8, ((b &&& 15#8) - 0#8).signExtend 32 = (b &&& 15#8).setWidth 32 - 0 := by decide +kernel
theorem nib_h0 : ∀ b : BitVec 8, ((b >>> 4) - 0#8).signExtend 32 = (b >>> 4).setWidth 32 - 0 := by decide +kernel
/-- The 32 weights of a block, from two vectors of 16 bytes: `off` is where they begin, z what is taken off. -/
theorem nibs (z : BitVec 32) (y : BitVec 8) (hy : (z = 8 ∧ y = 8#8) ∨ (z = 0 ∧ y = 0#8)) (m : W → BitVec 8) (p : W) (u v : Nat → BitVec 8) (h : ∀ i < 16, u i = (m (p + BitVec.ofNat 64 i) &&& 15#8) - y ∧ v i = (m (p + BitVec.ofNat 64 i) >>> 4) - y) :
    ∀ i < 16, (u i).signExtend 32 = w4 z m p i ∧ (v i).signExtend 32 = w4 z m p (16 + i) := fun i hi => by
  have h1 : ¬ 16 + i < 16 := by omega
  rw [(h i hi).1, (h i hi).2]
  simp only [w4, hi, h1, ↓reduceIte, Nat.add_sub_cancel_left]
  rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨nib_low' _, nib_high' _⟩
  · exact ⟨nib_l0 _, nib_h0 _⟩
theorem wholes (m : W → BitVec 8) (p : W) (u v : Nat → BitVec 8) (h : ∀ i < 16, u i = m (p + BitVec.ofNat 64 i) ∧ v i = m (p + BitVec.ofNat 64 (16 + i))) :
    ∀ i < 16, (u i).signExtend 32 = w8 m p i ∧ (v i).signExtend 32 = w8 m p (16 + i) := fun i hi => by rw [(h i hi).1, (h i hi).2]; exact ⟨rfl, rfl⟩
/-- What the pairs of 16 + 16 numbers come to. -/
theorem sum4 (A B : Nat → BitVec 32) (l : Nat → BitVec 32) (h : ∀ k < 4, l k = (A (2 * k) * B (2 * k) + A (2 * k + 1) * B (2 * k + 1)) + (A (8 + 2 * k) * B (8 + 2 * k) + A (8 + (2 * k + 1)) * B (8 + (2 * k + 1))) +
    (A (16 + 2 * k) * B (16 + 2 * k) + A (16 + (2 * k + 1)) * B (16 + (2 * k + 1))) + (A (16 + (8 + 2 * k)) * B (16 + (8 + 2 * k)) + A (16 + (8 + (2 * k + 1))) * B (16 + (8 + (2 * k + 1))))) :
    l 0 + l 1 + l 2 + l 3 = isum (fun t => A t * B t) 32 := by
  refine sum32 _ l fun k hk => ?_
  rw [h k hk]
  simp only [quad, Nat.mul_add, Nat.reduceMul, ← Nat.add_assoc, Nat.reduceAdd]

theorem soft_eq (E : Env) (h : BitVec 16) (r : BitVec 32) (hr : r = if ((h &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 then E.mul32 ((h &&& 0x7fff#16).setWidth 32 <<< 13) 0x77800000#32 else (h &&& 0x7fff#16).setWidth 32 <<< 13 ||| 0x7f800000#32) :
    r ||| sgn h = soft E h := by rw [hr]; rfl
theorem ones (x : BitVec 256) (i : Nat) (hi : i < 32) : (if (lane 8 (mk 8 32 fun _ => 255#8) i).msb then -lane 8 (mk 8 32 fun _ => 255#8) i else lane 8 (mk 8 32 fun _ => 255#8) i) = 1#8 := by
  rw [lane_mk (by decide) _ hi (by decide)]; rfl
theorem isum_add (g h : Nat → BitVec 32) : ∀ n, isum (fun j => g j + h j) n = isum g n + isum h n
  | 0 => rfl
  | n + 1 => by rw [isum, isum, isum, isum_add g h n]; ac_rfl
theorem plus128 (g : Nat → BitVec 32) : isum (fun j => g j + 128#32) 8 = isum g 8 + 1024#32 := isum_add g (fun _ => 128#32) 8
theorem isum_split (g : Nat → BitVec 32) (k : Nat) : ∀ n, isum g (k + n) = isum g k + isum (fun j => g (k + j)) n
  | 0 => (BitVec.add_zero _).symm
  | n + 1 => by rw [← Nat.add_assoc, isum, isum, isum_split g k n, BitVec.add_assoc]
theorem quarters (f : Nat → BitVec 8) : isum (fun j => (f j).signExtend 32) 32 = isum (fun j => (f (0 + j)).signExtend 32) 8 + isum (fun j => (f (8 + j)).signExtend 32) 8 + (isum (fun j => (f (16 + (0 + j))).signExtend 32) 8 + isum (fun j => (f (16 + (8 + j))).signExtend 32) 8) := by
  rw [isum_split _ 16 16, isum_split _ 8 8, isum_split _ 8 8]
  simp only [Nat.zero_add]
theorem less (a b c d : BitVec 32) : a + 1024#32 + (c + 1024#32) + (b + 1024#32 + (d + 1024#32)) - 0x1000#32 = a + b + (c + d) := by
  rw [show a + 1024#32 + (c + 1024#32) + (b + 1024#32 + (d + 1024#32)) = a + b + (c + d) + (1024#32 + 1024#32 + (1024#32 + 1024#32)) by ac_rfl, show 1024#32 + 1024#32 + (1024#32 + 1024#32) = 0x1000#32 from rfl, BitVec.add_sub_cancel]
/-- The sum of the four quarters of what two `psadbw` leave, less the 128 of each byte. -/
theorem usum (f : Nat → BitVec 8) (x y : BitVec 256) (hx : ∀ j < 16, lane 8 x j = f j ^^^ 0x80#8) (hy : ∀ j < 16, lane 8 y j = f (16 + j) ^^^ 0x80#8) :
    (lane 32 (psad x 0) 0 + lane 32 (psad y 0) 0 + (lane 32 (psad x 0) 2 + lane 32 (psad y 0) 2)) - 0x1000#32 = isum (fun j => (f j).signExtend 32) 32 := by
  have a := psad_low x f 0 (by omega) hx; have b := psad_low x f 1 (by omega) hx
  have c := psad_low y (fun j => f (16 + j)) 0 (by omega) hy; have d := psad_low y (fun j => f (16 + j)) 1 (by omega) hy
  simp only [Nat.mul_zero, Nat.mul_one] at a b c d
  rw [a, b, c, d]
  rw [plus128 (fun j => (f (0 + j)).signExtend 32), plus128 (fun j => (f (8 + j)).signExtend 32), plus128 (fun j => (f (16 + (0 + j))).signExtend 32), plus128 (fun j => (f (16 + (8 + j))).signExtend 32), quarters]
  exact less _ _ _ _

/-- RISC-V puts the number of 16 bits together from two bytes. -/
theorem half_sext (m : W → BitVec 8) (a : W) : ((m (a + 1)).signExtend 64 * (256 : BitVec 64)) ||| (m a).setWidth 64 = (ld m a 2).signExtend 64 := by
  have e : (m (a + 1)).signExtend 64 * (256 : BitVec 64) = (m (a + 1)).signExtend 64 <<< 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rfl
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have top : (ld m a 2).msb = (m (a + 1)).msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    exact ld_bit m a 2 15 (by omega)
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases h : i < 8
  · have h1 : i < 16 := by omega
    have h2 : i / 8 = 0 := by omega
    have h3 : i % 8 = i := by omega
    simp only [h, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, ite_eq_left (show i < 8 * 2 by omega)]
    rw [ld_bit m a 2 i (by omega), h2, h3, h0]
  · have h4 : i - 8 < 64 := by omega
    simp only [h, h4, decide_false, decide_true, Bool.not_false, Bool.true_and]
    rw [BitVec.getLsbD_of_ge (m a) i (by omega), Bool.or_false]
    by_cases h1 : i < 16
    · have h2 : i / 8 = 1 := by omega
      have h3 : i % 8 = i - 8 := by omega
      rw [ite_eq_left (show i - 8 < 8 by omega), ite_eq_left (show i < 8 * 2 by omega), ld_bit m a 2 i (by omega), h2, h3]
      rfl
    · rw [ite_eq_right (show ¬ i - 8 < 8 by omega), ite_eq_right (show ¬ i < 8 * 2 by omega), top]
theorem mul_shl (x : W) (k : Nat) (h : k < 64) : x * BitVec.ofNat 64 (2 ^ k) = x <<< k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) h)]
theorem mask15 (h : BitVec 16) (i : Nat) : (h &&& 0x7fff#16).getLsbD i = (decide (i < 15) && h.getLsbD i) := by
  by_cases c : i < 16
  · have : ∀ i < 16, (0x7fff#16).getLsbD i = decide (i < 15) := by decide
    rw [BitVec.getLsbD_and, this i c, Bool.and_comm]
  · rw [BitVec.getLsbD_of_ge _ i (by omega), BitVec.getLsbD_of_ge h i (by omega), Bool.and_false]
theorem up49 (h : BitVec 16) : (h.signExtend 64 * (562949953421312 : BitVec 64)) >>> 36 = wide ((h &&& 0x7fff#16).setWidth 32 <<< 13) := by
  rw [show h.signExtend 64 * (562949953421312 : BitVec 64) = h.signExtend 64 <<< 49 from mul_shl _ 49 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [wide, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, mask15]
  by_cases a : i < 13
  · have h1 : 36 + i < 49 := by omega
    simp [a, h1]
  · have h2 : 36 + i - 49 = i - 13 := by omega
    have h1 : ¬ 36 + i < 49 := by omega
    by_cases b : i < 28
    · have h3 : i - 13 < 15 := by omega
      have h4 : 36 + i < 64 := by omega
      have h5 : i - 13 < 16 := by omega
      have h6 : i < 32 := by omega
      have h7 : i - 13 < 64 := by omega
      have h8 : i - 13 < 32 := by omega
      simp [a, h1, h2, h3, h4, h5, h6, h7, h8, hi]
    · have h3 : ¬ i - 13 < 15 := by omega
      have h4 : ¬ 36 + i < 64 := by omega
      simp [h3, h4]
/-- The sign, from bit 15 put to bit 31. -/
theorem sgn16 (h : BitVec 16) : low (h.signExtend 64 * (65536 : BitVec 64)) &&& 0x80000000#32 = sgn h := by
  rw [show h.signExtend 64 * (65536 : BitVec 64) = h.signExtend 64 <<< 16 from mul_shl _ 16 (by omega)]
  have t : ∀ i < 32, (0x80000000#32).getLsbD i = decide (i = 31) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [sgn, low, BitVec.getLsbD_and, t i hi, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend]
  by_cases a : i = 31
  · subst a; simp [BitVec.msb_eq_getLsbD_last]
  · simp [a]
theorem sgn0 (h : BitVec 16) : low (h.signExtend 64) &&& 0x80000000#32 = sgn h := by rw [low, low_sext (by omega)]; rfl
theorem soft_eq' (E : Env) (h : BitVec 16) (r : BitVec 32) (hr : r = if ((h &&& 0x7fff#16).setWidth 32 <<< 13 : BitVec 32).ult 0xf800000#32 then E.mul32 ((h &&& 0x7fff#16).setWidth 32 <<< 13) 0x77800000#32 else (h &&& 0x7fff#16).setWidth 32 <<< 13 ||| 0x7f800000#32) :
    r &&& 0x7fffffff#32 ||| sgn h = soft' E h := by rw [hr]; rfl
theorem low_sub (x y : W) : low (x - y) = low x - low y := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, BitVec.toNat_setWidth, BitVec.toNat_sub]
  omega
theorem lowl : ∀ b : BitVec 8, low (b.setWidth 64 &&& 0xf) = (b &&& 15#8).setWidth 32 := by decide +kernel
theorem lowh : ∀ b : BitVec 8, low (b.setWidth 64 >>> 4) = (b >>> 4).setWidth 32 := by decide +kernel
theorem low_mul' (x y : W) : low (x * y) = low x * low y := low_mul x y
theorem low_s8 (b : BitVec 8) : low (b.signExtend 64) = b.signExtend 32 := lowb b
theorem low_s32 (b : BitVec 32) : low (b.signExtend 64) = b := by rw [low, low_sext (Nat.le_refl 32), BitVec.signExtend_eq]
/-- Added from the last to the first. -/
theorem back (g : Nat → BitVec 32) : isum (fun j => g (31 - j)) 32 = isum g 32 := by
  simp only [isum, Nat.reduceSub, BitVec.zero_add, show (0 : BitVec 32) = 0#32 from rfl]
  ac_rfl

/-! Two memories that are the same where the blocks of Q2_K, the numbers of b and their scales lie give the same sum. -/
theorem kval_congr (E : Env) (cvt mulr) {m m' : W → BitVec 8} {a b sb : W} {c : Nat} (hc : c < 8) (h : ∀ i < 84, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h1 : ∀ i < 32, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h2 : ∀ i < 4, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    kval E cvt mulr m' a b sb c = kval E cvt mulr m a b sb c := by
  have two : ∀ o, o + 2 ≤ 84 → ld m' (a + BitVec.ofNat 64 o) 2 = ld m (a + BitVec.ofNat 64 o) 2 := fun o ho => ld_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)
  unfold kval
  rw [ld_congr h2, show ld m' (a + 80) 2 = ld m (a + 80) 2 from two 80 (by omega), show ld m' (a + 82) 2 = ld m (a + 82) 2 from two 82 (by omega),
    isum_congr (n := 32) (f := fun t => kscale m' a c t * kq m' a c t * w8 m' b t) (g := fun t => kscale m a c t * kq m a c t * w8 m b t) fun t ht => by
      simp only [kscale, kq, w8]; rw [h _ (by omega), h _ (by omega), h1 t ht],
    isum_congr (n := 32) (f := fun t => - (kleast m' a c t * w8 m' b t)) (g := fun t => - (kleast m a c t * w8 m b t)) fun t ht => by
      simp only [kleast, w8]; rw [h _ (by omega), h1 t ht]]
theorem dotk_congr (E : Env) (cvt mulr) {m m' : W → BitVec 8} {a b sb : W} {n : Nat} (h : ∀ i < 84 * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h1 : ∀ i < 256 * n, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h2 : ∀ i < 32 * n, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    dotk E cvt mulr m' a b sb n = dotk E cvt mulr m a b sb n := blocks_congr fun k hk => by
  have off : ∀ (x : W) (q i s : Nat), x + BitVec.ofNat 64 q * BitVec.ofNat 64 s + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (q * s + i) := fun x q i s => by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  refine kval_congr E cvt mulr (Nat.mod_lt _ (by decide)) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
  · rw [show (84 : W) = BitVec.ofNat 64 84 from rfl, off]; exact h _ (by omega)
  · rw [show (32 : W) = BitVec.ofNat 64 32 from rfl, off]; exact h1 _ (by omega)
  · rw [show (4 : W) = BitVec.ofNat 64 4 from rfl, off]; exact h2 _ (by omega)

/-! The same for blocks of Q4_K and Q5_K. -/
theorem k5val_congr (E : Env) (cvt mulr) (h : W) {m m' : W → BitVec 8} {a b sb : W} {c : Nat} (hc : c < 8) (h0 : ∀ i < h.toNat + 144, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h1 : ∀ i < 32, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h2 : ∀ i < 4, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    k5val E cvt mulr h m' a b sb c = k5val E cvt mulr h m a b sb c := by
  have two : ld m' (a + 2) 2 = ld m (a + 2) 2 := ld_congr fun i hi => by
    rw [show (2 : W) = BitVec.ofNat 64 2 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h0 _ (by omega)
  have q : ∀ t < 32, k5q h m' a c t = k5q h m a c t := fun t ht => by
    have e : a + h + BitVec.ofNat 64 (16 + 32 * (c / 2) + t) = a + BitVec.ofNat 64 (h.toNat + (16 + 32 * (c / 2) + t)) := by rw [BitVec.ofNat_add h.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
    unfold k5q; rw [e, h0 _ (by omega), h0 _ (by omega)]
  have s1 : k5scale m' a c = k5scale m a c := by unfold k5scale; rw [h0 _ (by omega), h0 _ (by omega), h0 _ (by omega)]
  have s2 : k5least m' a c = k5least m a c := by unfold k5least; rw [h0 _ (by omega), h0 _ (by omega)]
  unfold k5val
  rw [ld_congr h2, ld_congr (m' := m') (m := m) (a := a) (n := 2) fun i hi => h0 i (by omega), two, s1, s2,
    isum_congr (n := 32) (f := fun t => (k5q h m' a c t).setWidth 32 * w8 m' b t) (g := fun t => (k5q h m a c t).setWidth 32 * w8 m b t) fun t ht => by simp only [w8]; rw [q t ht, h1 t ht],
    isum_congr (n := 32) (f := w8 m' b) (g := w8 m b) fun t ht => by simp only [w8]; rw [h1 t ht]]
theorem dotk5_congr (E : Env) (cvt mulr) {h : W} {m m' : W → BitVec 8} {a b sb : W} {n : Nat} (h0 : ∀ i < (h.toNat + 144) * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h1 : ∀ i < 256 * n, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h2 : ∀ i < 32 * n, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    dotk5 E cvt mulr h m' a b sb n = dotk5 E cvt mulr h m a b sb n := blocks_congr fun k hk => by
  have off : ∀ (x : W) (q i s : Nat), x + BitVec.ofNat 64 q * BitVec.ofNat 64 s + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (q * s + i) := fun x q i s => by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  refine k5val_congr E cvt mulr h (Nat.mod_lt _ (by decide)) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
  · rw [show h + 144 = BitVec.ofNat 64 (h.toNat + 144) by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl, off]
    refine h0 _ ?_
    have : k / 8 + 1 ≤ n := by omega
    calc k / 8 * (h.toNat + 144) + i < (k / 8 + 1) * (h.toNat + 144) := by rw [Nat.add_mul]; omega
      _ ≤ n * (h.toNat + 144) := Nat.mul_le_mul_right _ this
      _ = _ := Nat.mul_comm _ _
  · rw [show (32 : W) = BitVec.ofNat 64 32 from rfl, off]; exact h1 _ (by omega)
  · rw [show (4 : W) = BitVec.ofNat 64 4 from rfl, off]; exact h2 _ (by omega)

/-! The same for blocks of Q6_K. -/
theorem k6val_congr (E : Env) (cvt mulr) {m m' : W → BitVec 8} {a b sb : W} {c : Nat} (hc : c < 8) (h : ∀ i < 210, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h1 : ∀ i < 32, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h2 : ∀ i < 4, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    k6val E cvt mulr m' a b sb c = k6val E cvt mulr m a b sb c := by
  have two : ld m' (a + 208) 2 = ld m (a + 208) 2 := ld_congr fun i hi => by
    rw [show (208 : W) = BitVec.ofNat 64 208 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)
  unfold k6val
  rw [ld_congr h2, two, isum_congr (n := 32) (f := fun t => (m' (a + BitVec.ofNat 64 (192 + (2 * c + t / 16)))).signExtend 32 * (((k6q m' a c t).setWidth 32 - 32#32) * w8 m' b t))
    (g := fun t => (m (a + BitVec.ofNat 64 (192 + (2 * c + t / 16)))).signExtend 32 * (((k6q m a c t).setWidth 32 - 32#32) * w8 m b t)) fun t ht => by
      simp only [k6q, w8]; rw [h _ (by omega), h _ (by omega), h _ (by omega), h1 t ht]]
theorem dotk6_congr (E : Env) (cvt mulr) {m m' : W → BitVec 8} {a b sb : W} {n : Nat} (h : ∀ i < 210 * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h1 : ∀ i < 256 * n, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h2 : ∀ i < 32 * n, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    dotk6 E cvt mulr m' a b sb n = dotk6 E cvt mulr m a b sb n := blocks_congr fun k hk => by
  have off : ∀ (x : W) (q i s : Nat), x + BitVec.ofNat 64 q * BitVec.ofNat 64 s + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (q * s + i) := fun x q i s => by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  refine k6val_congr E cvt mulr (Nat.mod_lt _ (by decide)) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
  · rw [show (210 : W) = BitVec.ofNat 64 210 from rfl, off]; exact h _ (by omega)
  · rw [show (32 : W) = BitVec.ofNat 64 32 from rfl, off]; exact h1 _ (by omega)
  · rw [show (4 : W) = BitVec.ofNat 64 4 from rfl, off]; exact h2 _ (by omega)

/-! The same for blocks of weights of one bit. -/
theorem k1val_congr (E : Env) (cvt mulr) {m m' : W → BitVec 8} {a b sb : W} {c : Nat} (hc : c < 4) (h : ∀ i < 18, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h1 : ∀ i < 32, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h2 : ∀ i < 4, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    k1val E cvt mulr m' a b sb c = k1val E cvt mulr m a b sb c := by
  have two : ld m' a 2 = ld m a 2 := ld_congr fun i hi => h _ (by omega)
  unfold k1val
  rw [ld_congr h2, two, isum_congr (n := 32) (f := fun t => ((k1q m' a c t).setWidth 32 - 1#32) * w8 m' b t) (g := fun t => ((k1q m a c t).setWidth 32 - 1#32) * w8 m b t) fun t ht => by
      simp only [k1q, w8]; rw [h _ (by omega), h1 t ht]]
theorem dotk1_congr (E : Env) (cvt mulr) {m m' : W → BitVec 8} {a b sb : W} {n : Nat} (h : ∀ i < 18 * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h1 : ∀ i < 128 * n, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h2 : ∀ i < 16 * n, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    dotk1 E cvt mulr m' a b sb n = dotk1 E cvt mulr m a b sb n := blocks_congr fun k hk => by
  have off : ∀ (x : W) (q i s : Nat), x + BitVec.ofNat 64 q * BitVec.ofNat 64 s + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (q * s + i) := fun x q i s => by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  refine k1val_congr E cvt mulr (Nat.mod_lt _ (by decide)) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
  · rw [show (18 : W) = BitVec.ofNat 64 18 from rfl, off]; exact h _ (by omega)
  · rw [show (32 : W) = BitVec.ofNat 64 32 from rfl, off]; exact h1 _ (by omega)
  · rw [show (4 : W) = BitVec.ofNat 64 4 from rfl, off]; exact h2 _ (by omega)

/-! The same for blocks of Q2_0. -/
theorem k20val_congr (E : Env) (cvt mulr) {m m' : W → BitVec 8} {a b sb : W} {c : Nat} (hc : c < 2) (h : ∀ i < 18, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h1 : ∀ i < 32, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h2 : ∀ i < 4, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    k20val E cvt mulr m' a b sb c = k20val E cvt mulr m a b sb c := by
  have two : ld m' a 2 = ld m a 2 := ld_congr fun i hi => h _ (by omega)
  unfold k20val
  rw [ld_congr h2, two, isum_congr (n := 32) (f := fun t => ((k20q m' a c t).setWidth 32 - 1#32) * w8 m' b t) (g := fun t => ((k20q m a c t).setWidth 32 - 1#32) * w8 m b t) fun t ht => by
      simp only [k20q, w8]; rw [h _ (by omega), h1 t ht]]
theorem dotk20_congr (E : Env) (cvt mulr) {m m' : W → BitVec 8} {a b sb : W} {n : Nat} (h : ∀ i < 18 * n, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i))
    (h1 : ∀ i < 64 * n, m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) (h2 : ∀ i < 8 * n, m' (sb + BitVec.ofNat 64 i) = m (sb + BitVec.ofNat 64 i)) :
    dotk20 E cvt mulr m' a b sb n = dotk20 E cvt mulr m a b sb n := blocks_congr fun k hk => by
  have off : ∀ (x : W) (q i s : Nat), x + BitVec.ofNat 64 q * BitVec.ofNat 64 s + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (q * s + i) := fun x q i s => by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  refine k20val_congr E cvt mulr (Nat.mod_lt _ (by decide)) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
  · rw [show (18 : W) = BitVec.ofNat 64 18 from rfl, off]; exact h _ (by omega)
  · rw [show (32 : W) = BitVec.ofNat 64 32 from rfl, off]; exact h1 _ (by omega)
  · rw [show (4 : W) = BitVec.ofNat 64 4 from rfl, off]; exact h2 _ (by omega)

end Ki.Vec
