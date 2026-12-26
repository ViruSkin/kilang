import Ki.Code.Terms
/-! Bytes of memory: what a store leaves alone. -/
namespace Ki.Code
open Ki

theorem st_at (m : Mem) (a : W) (n : Nat) (v x : W) : st m a n v x = if (x - a).toNat < n then (v >>> (8 * (x - a).toNat)).setWidth 8 else m x := rfl

theorem ld_congr {m m' : Mem} : ∀ {n : Nat} {a : W}, (∀ i < n, m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) → ld m a n = ld m' a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih : ld m (a + 1) n = ld m' (a + 1) n := by
      refine ld_congr fun i hi => ?_
      have := h (i + 1) (by omega)
      have e : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [e]; exact this
    simp only [ld, ih, h0]

/-- The byte i of what is there. -/
theorem ld_byte (m : Mem) : ∀ (n : Nat) (a : W) (i : Nat), n ≤ 8 → i < n → ((ld m a n) >>> (8 * i)).setWidth 8 = m (a + BitVec.ofNat 64 i)
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, a, 0, h8, _ => by
    simp only [ld, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hj]
  | n + 1, a, i + 1, h8, hi => by
    have ih := ld_byte m n (a + 1) i (by omega) (by omega)
    have e : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [← e, ← ih]
    simp only [ld]
    generalize ld m (a + 1) n = z
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have a1 : 8 * (i + 1) + j < 64 := by omega
    have a2 : ¬ (8 * (i + 1) + j < 8) := by omega
    have a3 : 8 * (i + 1) + j - 8 = 8 * i + j := by omega
    have a4 : (m a).getLsbD (8 * (i + 1) + j) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hj, a1, a2, a3, a4]
    simp

theorem ld_high (m : Mem) : ∀ (n : Nat) (a : W) (j : Nat), n ≤ 8 → 8 * n ≤ j → (ld m a n).getLsbD j = false
  | 0, _, _, _, _ => by simp [ld]
  | n + 1, a, j, h8, hj => by
    have ih := ld_high m n (a + 1) (j - 8) (by omega) (by omega)
    have a4 : (m a).getLsbD j = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [ld, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, ih, a4, BitVec.getLsbD_setWidth]
    simp

theorem ld_bit (m : Mem) (n : Nat) (a : W) (h8 : n ≤ 8) (j : Nat) (hj : j < 8 * n) :
    (ld m a n).getLsbD j = (m (a + BitVec.ofNat 64 (j / 8))).getLsbD (j % 8) := by
  rw [← ld_byte m n a (j / 8) h8 (by omega)]
  have : j % 8 < 8 := Nat.mod_lt _ (by decide)
  have e : 8 * (j / 8) + j % 8 = j := by omega
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, this, e]

theorem getLsbD_mask (v : W) (n j : Nat) (hn : n ≤ 64) : (v &&& BitVec.ofNat 64 (2 ^ n - 1)).getLsbD j = (v.getLsbD j && decide (j < n)) := by
  rw [BitVec.getLsbD_and]; congr 1
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : j < n <;> simp [h]; omega

/-- Fewer bytes are the low part of more. -/
theorem ld_low (m : Mem) (a : W) (n : Nat) (hn : n ≤ 8) : ld m a n = ld m a 8 &&& BitVec.ofNat 64 (2 ^ (8 * n) - 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_mask _ _ _ (by omega)]
  by_cases h : j < 8 * n
  · rw [ld_bit m n a hn j h, ld_bit m 8 a (by omega) j (by omega)]; simp [h]
  · rw [ld_high m n a j hn (by omega)]; simp [h]

theorem sub_ofNat (a : W) (i : Nat) (hi : i < 2 ^ 64) : (a + BitVec.ofNat 64 i - a).toNat = i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp; omega

theorem st_in (m : Mem) (a : W) (n : Nat) (v : W) (i : Nat) (hn : n ≤ 8) (hi : i < n) :
    st m a n v (a + BitVec.ofNat 64 i) = (v >>> (8 * i)).setWidth 8 := by
  simp only [st, sub_ofNat a i (by omega), hi, if_true]

theorem ld_st (m : Mem) (a : W) (v : W) : ld (st m a 8 v) a 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [ld_bit _ 8 a (by omega) j (by omega), st_in _ _ _ _ _ (by omega) (by omega)]
  have : j % 8 < 8 := Nat.mod_lt _ (by decide)
  have e : 8 * (j / 8) + j % 8 = j := by omega
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, this, e]

theorem st_out {m : Mem} {a : W} {n : Nat} {v x : W} (h : ∀ i < n, x ≠ a + BitVec.ofNat 64 i) : st m a n v x = m x := by
  rw [st_at]; split
  · rename_i hi
    refine absurd ?_ (h _ hi)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · rfl

/-- Of what is stored the low bytes alone count. -/
theorem st_low {m : Mem} {a : W} {n : Nat} {v w : W} (hn : n ≤ 8)
    (h : v &&& BitVec.ofNat 64 (2 ^ (8 * n) - 1) = w &&& BitVec.ofNat 64 (2 ^ (8 * n) - 1)) : st m a n v = st m a n w := by
  refine Mem.ext' (fun x => ?_) rfl
  rw [st_at, st_at]; split
  · rename_i hi
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have := congrArg (fun z => BitVec.getLsbD z (8 * (x - a).toNat + j)) h
    simp only [getLsbD_mask _ _ _ (show 8 * n ≤ 64 by omega)] at this
    have h1 : 8 * (x - a).toNat + j < 8 * n := by omega
    simp only [h1, decide_true, Bool.and_true] at this
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, this]
  · rfl

/-- The word of `n` bytes from a on lies at the numbers a to a + n: there is no way round the end of the memory. -/
theorem addr_nat {a : W} {i : Nat} (h : a.toNat + i < 2 ^ 64) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ld_st_other {m : Mem} {a b : W} {v : W} (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) : ld (st m a 8 v) b 8 = ld m b 8 := by
  apply ld_congr; intro i hi
  apply st_out; intro j hj e
  have := congrArg BitVec.toNat e
  rw [addr_nat (by omega), addr_nat (by omega)] at this
  omega

end Ki.Code
